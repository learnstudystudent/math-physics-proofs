"""Read-only replay of this review bundle. Python >=3.10. No network."""
import argparse
import csv
import hashlib
import json
import math
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit

ROOT=Path(__file__).resolve().parent


def need(x,msg):
    if not x:
        raise ValueError(msg)


def rows(n):
    with (ROOT/n).open(encoding='utf-8-sig',newline='') as fp:
        return list(csv.DictReader(fp))


def read(n):
    return json.loads((ROOT/n).read_bytes())


class CheckReport(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links=[]
        self.ids=set()
        self.invalid=[]
        self.body=[]
    def handle_starttag(self, tag, attrs):
        d=dict(attrs)
        if 'id' in d:self.ids.add(d['id'])
        if tag in ('script','iframe','q','embed','img'):self.invalid.append(tag)
        if tag=='a' and 'href' in d:self.links.append(d['href'])
    def handle_data(self, data):
        self.body.append(data)


def verify_bundle():
    expected={}
    for line in (ROOT/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        h,f=line.split('  ',1)
        need(Path(f).name==f and f not in expected,'name or duplicate')
        need(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h, f)
        expected[f]=h
    print('PASS   integrity of',len(expected),'listed files')
    r=CheckReport()
    r.feed((ROOT/'review_zh.html').read_text(encoding='utf8'))
    for target in r.links:
        if target.startswith('#'):
            need(target[1:] in r.ids,target)
        elif target.startswith('https://'):
            need(urlsplit(target).netloc,target)
        else:
            need((ROOT/target).is_file(),target)
    need(not r.invalid,'unexpected HTML')
    for phrase in ['q < Q 时 H′ 的首零更早','q > Q 时 H′ 的首零更晚','1.6968751402421','3.0055093692002']:
        need(phrase in ''.join(r.body),phrase)
    print('PASS   report fragments, formula text and local links (no network)')
    s=read('coverage.json')
    q=rows('queries.csv')
    t=rows('index_hits.csv')
    j=read('deposits.json')
    need(len(q)==s['n_queries'] and len(t)==s['n_links_after_casefold'],'row counts')
    need(sum(int(x['returned']) for x in q)==s['n_hits_with_overlap'],'hit count')
    need(len(j)==s['n_deposits'],'deposit count')
    need(sum(len(v['matched_files']) for v in j.values())==s['n_files_checked'],'file count')
    need(len(read('github_files.json'))==19,'GitHub file count')
    need(read('problem_snapshot.json')['ref']=='OP-2912','problem id')
    need(len(read('reviewed_versions.json'))==4,'source versions')
    print('PASS   local query and evidence tables (counts only)')


def replay():
    import check_examples as e
    import check_all_couplings as a
    import check_switch as w
    data=dict(scalar=e.scalar_check(),covers=e.covers())
    need(json.loads(json.dumps(data))==read('certificates.json'),'two samples')
    print('PASS   fourth-power obstruction, scalar separation, 2 sample couplings')
    need(json.loads(json.dumps(a.certify()))==read('all_couplings.json'),'all coupling results')
    print('PASS   235 classes, 25 polynomials, 23 exclusions and both exceptional factors')
    result=w.verify()
    old=read('switch_checks.json')
    for k in ('integer_Laurent_identities','checks_with_floating_trigonometry','lengths_inclusive'):
        need(result[k]==old[k],k)
    need(math.isclose(result['q_3_1'],old['q_3_1'],abs_tol=1.e-12,rel_tol=0),'q_3_1')
    need(result['max_abs_scaled_error']<1.e-9,'spot checks')
    print('PASS   36 Laurent identities, 108 floating-point diagnostics')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--sympy',action='store_true',help='redo resultants by a second method')
    options=p.parse_args()
    verify_bundle()
    replay()
    if options.sympy:
        import independent_sympy as independent
        independent.verify()
    print('PASS   finite computations only. No test establishes research priority.')
