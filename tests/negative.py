"""Mutation tests. Run via lean/verify.sh with its temporary module path."""
from pathlib import Path
import tempfile
import subprocess

src = (Path(__file__).resolve().parents[1]/'lean/StatementK247.lean').read_text()
src = src.split(' := by')[0].replace('import RoomK247','import StatementK247').replace('theorem independent_square_packets :','example :') + ' := independent_square_packets\n'
cases = [
    ('base_one', '2 ≤ b →', '1 ≤ b →'),
    ('unrestricted_free_bits', 'V x ⊆ F', 'V x ⊆ Set.univ'),
    ('reversed_spacing', 's k+k < s (k+1)', 's k+k > s (k+1)'),
    ('arbitrary_support', 'A ⊆ Q ∪ F', 'A ⊆ Set.univ'),
]
with tempfile.TemporaryDirectory() as tmp:
    control = Path(tmp)/'control.lean'
    control.write_text(src)
    subprocess.run(['lean', control.name],cwd=tmp,check=True)
    print('unchanged statement accepted',flush=True)
    for label, old, new in cases:
        assert src.count(old) == 1
        path = Path(tmp)/(label+'.lean')
        path.write_text(src.replace(old,new))
        proc = subprocess.run(['lean',path.name],cwd=tmp,capture_output=True,text=True)
        out = proc.stdout + proc.stderr
        if proc.returncode != 1 or 'error' not in out or not any(
                s in out.lower() for s in ('type mismatch','omega could not prove','tactic `omega` failed','application type mismatch')):
            raise RuntimeError(label+'\n'+out[:1400])
        print(label, 'rejected',flush=True)
