"""Generate Lean certificates, with exact source comparison via --check."""
from pathlib import Path
import argparse
from franel_check import tables

ROOT=Path(__file__).resolve().parent


def horner(coeff, params):
    if not coeff:
        return "0"
    if not params:
        return str(coeff[()])
    axis = params[0]
    groups = {}
    for e, a in coeff.items():
        groups.setdefault(e[0], {})[e[1:]] = a
    expr = None
    for j in range(max(groups), -1, -1):
        if expr is not None:
            expr = "(" + axis + " * " + expr + ")"
        if j in groups:
            c = horner(groups[j], params[1:])
            expr = c if expr is None else "(" + c + " + " + expr + ")"
    return expr


def emit(rows):
    s="""import FranelCore

/-! All coefficients are checked by ring normalization, with positive sign
proved separately over the whole nonnegative orthant. -/
namespace Franel
set_option maxHeartbeats 0
set_option maxRecDepth 20000

"""
    for name,xs,expr,p in rows:
        coeff={tuple(e['xyz'.index(x)] for x in xs):n for e,n in p.items()}
        if len(coeff)!=len(p):raise ArithmeticError("missing variable")
        out=horner(coeff,xs)
        names=' '.join(xs)
        cond=' '.join(f'(h{x} : 0 ≤ {x})' for x in xs)
        s+=f"""def {name}Table ({names} : ℚ) : ℚ :=
  {out}

theorem {name}_id ({names} : ℚ) :
    131072 * remTerm {expr} = {name}Table {names} := by
  unfold remTerm scale symmTerm flow tri {name}Table
  ring

theorem {name}_pos {{{names} : ℚ}} {cond} : 0 < remTerm {expr} := by
  have ht : 0 < {name}Table {names} := by
    unfold {name}Table
    positivity
  rw [← {name}_id] at ht
  exact pos_of_mul_pos_right ht (by norm_num)

"""
    return s+"end Franel\n"


def far_files():
    from franel_check import groups
    from math import comb
    M,H,R=groups()
    def head(imports):
        return "".join(f"import {m}\n" for m in imports)+"""
/-! Generated from integer tables. The identities are checked by Lean. -/
namespace Franel
set_option maxHeartbeats 0
set_option maxRecDepth 20000

"""
    def fun(name,p,xs="xy"):
        q={(a,b):n for (a,b,c),n in p.items()}
        if len(q)!=len(p):raise ArithmeticError(name)
        expr=horner(q,xs).replace("+ -","+ -")
        return f"def {name} ({' '.join(xs)} : ℚ) : ℚ :=\n  {expr}\n\n"
    pre=head(["FranelCore"])
    for i,p in enumerate(M):pre+=fun("deg"+str(i),p,"hp")
    pre+="""theorem degree_id (h p d : ℚ) :
    remTerm (d*h) (d*p) d = d^13 *
      (deg0 h p + d*deg1 h p + d^2*deg2 h p + d^3*deg3 h p + d^4*deg4 h p) := by
  unfold remTerm scale symmTerm flow tri deg0 deg1 deg2 deg3 deg4
  ring

end Franel
"""
    yield "FranelLayers",pre
    pre=head(["FranelLayers"])
    for i,p in enumerate(H):
        pre+=fun("hom"+str(i),p)+f"""theorem hom{i}_id (x y : ℚ) :
    deg{i} (x+1) (2+2*x+y) = hom{i} x y := by
  unfold deg{i} hom{i}
  ring

"""
    yield "FranelHom",pre+"end Franel\n"
    pre=head(["FranelHom"])
    for i,p in enumerate(R):
        name="tab"+str(i)
        e=" + ".join(f"{2**(j-i)*comb(j,i)} * hom{j} x y" for j in range(i,5))
        square=" + 1854662*x^8*(x-1)^2" if i==0 else ""
        names=" ".join("hom"+str(j) for j in range(i,5))
        pre+=fun(name,p)+f"""theorem {name}_id (x y : ℚ) :
    {name} x y{square} = {e} := by
  unfold {name} {names}
  ring

theorem {name}_pos {{x y : ℚ}} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < {name} x y := by
  unfold {name}
  positivity

"""
    yield "FranelTables",pre+"end Franel\n"
    pre=head(["FranelTables"])+"""theorem rem_far_id (x y d : ℚ) :
    remTerm (d*(x+1)) (d*(2+2*x+y)) d =
      d^13 * ((tab0 x y + 1854662*x^8*(x-1)^2) + (d-2)*tab1 x y +
        (d-2)^2*tab2 x y + (d-2)^3*tab3 x y + (d-2)^4*tab4 x y) := by
  rw [degree_id, hom0_id, hom1_id, hom2_id, hom3_id, hom4_id,
    tab0_id, tab1_id, tab2_id, tab3_id, tab4_id]
  ring

theorem far_pos {h p d : ℚ} (hh : d ≤ h) (hp : 2*h ≤ p) (hd : 2 ≤ d) :
    0 < remTerm h p d := by
  have h0 : 0 < d := by linarith
  let x := (h-d)/d
  let y := (p-2*h)/d
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hh) h0.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hp) h0.le
  have he := rem_far_id x y d
  have hx' : d*x = h-d := mul_div_cancel₀ _ h0.ne'
  have hy' : d*y = p-2*h := mul_div_cancel₀ _ h0.ne'
  rw [show d*(x+1) = h by linear_combination hx',
      show d*(2+2*x+y) = p by linear_combination 2*hx' + hy'] at he
  rw [he]
  have hs : 0 ≤ d-2 := sub_nonneg.mpr hd
  have ha := tab0_pos hx hy
  have hb := tab1_pos hx hy
  have hc := tab2_pos hx hy
  have hf := tab3_pos hx hy
  have hg := tab4_pos hx hy
  generalize d-2 = w at hs ⊢
  positivity

end Franel
"""
    yield "FranelFar",pre


if __name__=="__main__":
    cl=argparse.ArgumentParser(description=__doc__)
    cl.add_argument("--check",action="store_true")
    args=cl.parse_args()
    rows=list(tables())
    for name,s in list(far_files())+[("FranelNear",emit(rows[1:]))]:
        out=ROOT/(name+".lean")
        if args.check:
            if out.read_text(encoding="utf8")!=s:raise SystemExit(name+" differs")
            print("MATCH",name)
        else:
            out.write_bytes(s.encode("utf8"))
            print("WROTE",name)
