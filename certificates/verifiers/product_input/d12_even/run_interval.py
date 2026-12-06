"""Compile the exact prefix checker and supply the rational proper-sector prices."""
import subprocess
import sys
import tempfile
from pathlib import Path
from shared import budgets
from shared import ratio

here=Path(__file__).resolve().parent
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'interval'
        subprocess.run(['g++','-O2','-std=c++17',str(here/'interval.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for q in map(int,sys.argv[1:]):
            assert [k for k in range(2,q+1,2) if ratio(q,11,k)>1]==[q]
            prices=' '.join(map(str,budgets(q,11)))+'\n'
            path=Path(tmp)/f'open-{q}.txt'
            subprocess.run([str(exe),str(q),'11',str(path)],input=prices,text=True,check=True)
            # Kept outside the repository when only the count is needed.
            import os
            if os.environ.get('LIEB_INTERVAL_OUTPUT'):
                import shutil
                shutil.copyfile(path,Path(os.environ['LIEB_INTERVAL_OUTPUT'])/path.name)
