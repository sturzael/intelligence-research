import json,sys,subprocess,tempfile,re
# usage: nanoda.py EXPORT  - runs nanoda on an export file; only Lean's three standard axioms are allowed.
c={"export_file_path":sys.argv[1],"use_stdin":False,"num_threads":1,"stack_size_bytes":1<<30,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":True,"nat_extension":True,"string_extension":True,"print_success_message":True,"pp_declars":sys.argv[2:],"pp_to_stdout":True,"pp_options":{"explicit":False,"proofs":False,"indent":2,"width":100}}
f=tempfile.NamedTemporaryFile('w',suffix='.json',delete=False);json.dump(c,f);f.close()
import os
r=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),"ext/nanoda_lib/target/release/nanoda_bin"),f.name],capture_output=True,text=True)
print(r.stdout[-3000:],r.stderr[-1500:],"exit",r.returncode);sys.exit(r.returncode)
