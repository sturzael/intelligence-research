# usage: bwcross.sh d rounds special samples seed n : compares bw.cpp with chk_wide.py, one line per algorithm
d=$1; n=$6
timeout 100 ./bwlist $1 $2 $3 $4 $5 $n | grep "^LIST n=$n " > L.txt
awk '{print $3, $4}' L.txt > L.a
sed -E 's/^LIST n=[0-9]+ [01] [01]  //' L.txt | timeout 300 python3 -B chk_wide.py $d $n | sed -E 's/^n=[0-9]+ disagree=(True|False) wait=(True|False) .*/\1 \2/; s/True/1/g; s/False/0/g' > L.b
echo "d=$d rounds=$2 n=$n: $(wc -l < L.a) algorithms, $(wc -l < L.b) checked, $(paste -d' ' L.a L.b | awk '$1!=$3 || $2!=$4' | wc -l) differences; disagree $(awk '$1==1' L.a | wc -l), wait $(awk '$2==1' L.a | wc -l)"
