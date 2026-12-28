with(ListTools):
with(combinat):
with(Physics):
with(Threads):
with(GroupTheory):
interface(labelling=false):

Setup(mathematicalnotation=true, anticommutativecolor=olive):
Setup(anticommutativeprefix={phi,theta,tau,eta,psi,rho}):


#Protecting variable names to avoid non-omniscient program user errors.
protect(a);
protect(m);
protect(n);
protect(p);
protect(h);
protect(e);
protect(s);
protect(sbar);
protect(sEt);
protect(sbarEt);
protect(beta);
protect(alpha);
protect(box):
protect(circle):


read "./lib/sparts.mpl";
read "./lib/types.mpl";
read "./lib/operators.mpl";
read "./lib/basis.mpl";
read "./lib/CMS.mpl";
read "./lib/visual.mpl";

# Optional experimental Bernstein-operator modules (not bundled in the public repo):
if FileTools:-Exists("./lib/sBern_1.mpl") then
    read "./lib/sBern_1.mpl";
end if;
if FileTools:-Exists("./lib/bernsteinLAV.mpl") then
    read "./lib/bernsteinLAV.mpl";
end if;
####################################################################################################
#interface(screenwidth=100);
