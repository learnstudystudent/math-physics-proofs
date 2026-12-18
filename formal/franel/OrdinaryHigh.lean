import FranelInteger

/-! A uniform second-coefficient obstruction for ordinary powers m >= 4.
All variables in this module are rational. The five bases are doubled. -/
namespace OrdinaryHigh

def A (n : ℚ) := n*(n+1)
def B (n : ℚ) := (n-1)*(n-2)
def C (n : ℚ) := n*(n-1)
def U (n : ℚ) := 2*(n^2-1)
def V (n : ℚ) := 2*n^2

def D (n : ℚ) (m : ℕ) := A n ^ m + B n ^ m - 2*C n ^ m + U n ^ m - V n ^ m
def K (n : ℚ) (m : ℕ) :=
  (V n - A n)*A n ^ m + (V n - B n)*B n ^ m - 2*(V n - C n)*C n ^ m
def L (n : ℚ) (m : ℕ) :=
  n*(V n - A n)*A n ^ m - (n-1)*(V n - B n)*B n ^ m

theorem L_step (n : ℚ) (m : ℕ) :
    L n (m+1) = A n * L n m + (A n - B n)*(n-1)*(V n - B n)*B n^m := by
  unfold L
  simp only [pow_succ]
  ring

theorem K_step (n : ℚ) (m : ℕ) :
    K n (m+1) = C n * K n m + 2*L n m := by
  unfold K L
  simp only [pow_succ]
  unfold A B C
  ring

theorem D_step (n : ℚ) (m : ℕ) :
    D n (m+1) = V n * D n m - K n m - 2*U n ^ m := by
  unfold D K
  simp only [pow_succ]
  unfold U V
  ring

theorem L_start (x : ℚ) :
    L (x+2) 1 = (x+1)*(x^3+15*x^2+36*x+24) := by
  unfold L A B V
  ring

theorem K_start (x : ℚ) :
    K (x+2) 3 = 4*(x+1)*(x^5+23*x^4+110*x^3+226*x^2+220*x+84) := by
  unfold K A B C V
  ring

theorem D_start (x : ℚ) :
    D (x+2) 4 = -(8*(x+1)*(x^5+32*x^4+186*x^3+443*x^2+476*x+192)) := by
  unfold D A B C U V
  ring

theorem L_pos {n : ℚ} (hn : 2 ≤ n) (m : ℕ) (hm : 1 ≤ m) : 0 < L n m := by
  have hx : 0 ≤ n-2 := by linarith
  have ht : 0 < n-1 := by linarith
  have h : 0 < n := by linarith
  induction m, hm using Nat.le_induction with
  | base =>
    have he := L_start (n-2)
    rw [sub_add_cancel] at he
    rw [he]
    positivity
  | succ m _ ih =>
    have ha : 0 < A n := by unfold A; positivity
    have hb : 0 ≤ B n := by unfold B; positivity
    have hc : 0 < A n - B n := by unfold A B; linarith
    have hd : 0 < V n - B n := by unfold V B; nlinarith
    rw [L_step]
    positivity

theorem K_pos {n : ℚ} (hn : 2 ≤ n) (m : ℕ) (hm : 3 ≤ m) : 0 < K n m := by
  have hx : 0 ≤ n-2 := by linarith
  have ht : 0 < n-1 := by linarith
  have h : 0 < n := by linarith
  induction m, hm using Nat.le_induction with
  | base =>
    have he := K_start (n-2)
    rw [sub_add_cancel] at he
    rw [he]
    positivity
  | succ m hlow ih =>
    have ha : 0 < C n := by unfold C; positivity
    have hb := L_pos hn m (by omega)
    rw [K_step]
    positivity

theorem obstruction {n : ℚ} (hn : 2 ≤ n) (m : ℕ) (hm : 4 ≤ m) : D n m < 0 := by
  have hx : 0 ≤ n-2 := by linarith
  induction m, hm using Nat.le_induction with
  | base =>
    have he := D_start (n-2)
    rw [sub_add_cancel] at he
    rw [he, neg_lt_zero]
    positivity
  | succ m hlow ih =>
    have ha : 0 < U n := by unfold U; nlinarith
    have hb : 0 < V n := by unfold V; nlinarith
    have hc := K_pos hn m (by omega)
    rw [D_step]
    linarith only [mul_neg_of_pos_of_neg hb ih, hc, pow_pos ha m]

end OrdinaryHigh
