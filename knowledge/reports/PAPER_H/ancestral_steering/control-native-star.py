from fractions import Fraction as F
import json
import math
import platform
import numpy as np
from scipy.linalg import logm

def params(q):
    return F(q-1,q**3),F(-1,q-1),F(q-1,q)

def initial(q,i):
    return [F(0)]*q,[F(j==i) for j in range(q)]

def g_row(v,g,i):
    return v[i]+g*(sum(v)-v[i])

def f_read(x,i,a,g):
    u,v=x
    return v[i]+a*g_row(u,g,i)

def d_read(x,i,a,g):
    u,v=x
    return a*g_row(u,g,i)+a*g_row(v,g,i)

def reflect_D(x):
    u,v=x
    return [-u[i]-2*v[i] for i in range(len(u))],list(v)

def reflect_F(x,i,a,g):
    u,v=x
    out=list(v)
    out[i]-=2*f_read(x,i,a,g)
    return list(u),out

def reflect_E(x,a,g):
    u,v=x
    return list(u),[v[i]-2*f_read(x,i,a,g) for i in range(len(u))]

def double_individual(x,i,a,g):
    for _ in range(2):
        x=reflect_F(reflect_D(x),i,a,g)
    return x

def compact_individual(x,i,a,g):
    u,v=x
    d,f=d_read(x,i,a,g),f_read(x,i,a,g)
    u,v=list(u),list(v)
    u[i]+=4*f-8*d
    v[i]+=-8*a*f-4*(1-4*a)*d
    return u,v

def double_grouped(x,a,g):
    for _ in range(2):
        x=reflect_E(reflect_D(x),a,g)
    return x

def reads(x,a,g):
    return [f_read(x,i,a,g) for i in range(len(x[0]))]

def normsq(x,a,g):
    u,v=x
    return sum(u[i]*d_read(x,i,a,g)+v[i]*f_read(x,i,a,g) for i in range(len(u)))

def cone_energy(x,i,q,a,g):
    u,v=x
    C=g_row(u,g,i)
    return (a*C+v[i])**2+(q-1)*a*a*C*C

def root_energy(x,a,g,rho):
    u,_=x
    return a*rho*sum(u[i]*g_row(u,g,i) for i in range(len(u)))

def energies(x,q,a,g,rho):
    return [cone_energy(x,i,q,a,g) for i in range(q)],root_energy(x,a,g,rho)

def step_checks(x,q,a,g,rho):
    C,R=energies(x,q,a,g,rho)
    assert all(c>=0 for c in C) and R>=0
    assert sum(C)+R==normsq(x,a,g)
    assert all(f*f<=c for f,c in zip(reads(x,a,g),C))
    return q+2

def exact():
    n=0
    report=[]
    for q in range(2,31):
        a,g,rho=params(q)
        mu=F(1,q*q)
        i,j=0,q-1
        for source,target in ((i,j),(j,i)):
            x=initial(q,source)
            first=double_individual(x,source,a,g)
            assert first==compact_individual(x,source,a,g);n+=1
            z=double_individual(first,target,a,g)
            zrev=double_individual(double_individual(x,target,a,g),source,a,g)
            forward=16*a*g*(2*a-1)**3; reverse=-64*a**3*g**3*(2*a-1)
            assert f_read(z,target,a,g)==forward;n+=1
            assert f_read(zrev,target,a,g)==reverse;n+=1
            assert forward>abs(reverse)>0;n+=1
            for y in (first,z,zrev):
                assert normsq(y,a,g)==1;n+=1
                n+=step_checks(y,q,a,g,rho)
            grp=double_grouped(x,a,g)
            assert f_read(grp,target,a,g)==8*mu*(1-mu)/q;n+=1
            assert normsq(grp,a,g)==1;n+=1
            n+=step_checks(grp,q,a,g,rho)
        # Entire ascending and descending sweeps; exact conservation
        # and a relabelling negative control. Do not extrapolate signs.
        if q<=14:
            all_reads=[]
            ar,dr=[],[]
            for source in range(q):
                x=initial(q,source)
                y=x
                for l in range(q):
                    z=double_individual(y,l,a,g)
                    assert z==compact_individual(y,l,a,g);n+=1
                    assert normsq(z,a,g)==1;n+=1
                    n+=step_checks(z,q,a,g,rho)
                    y=z
                ar.append(reads(y,a,g))
                y=x
                for l in reversed(range(q)):
                    y=double_individual(y,l,a,g)
                dr.append(reads(y,a,g))
                assert normsq(y,a,g)==1;n+=1
            for j in range(q):
                for i in range(q):
                    assert ar[j][i]==dr[q-1-j][q-1-i];n+=1
            forward_positive=all(ar[i][j]>0 for i in range(q) for j in range(i+1,q))
            reverse_negative=all(ar[j][i]<0 for i in range(q) for j in range(i+1,q))
            bigger_energy=all(ar[i][j]**2>ar[j][i]**2 for i in range(q) for j in range(i+1,q))
            report.append(dict(q=q,full_sweep_first_to_last=str(ar[0][-1]),last_to_first=str(ar[-1][0]),
                all_forward_positive=forward_positive,all_reverse_negative=reverse_negative,
                all_forward_response_energies_larger=bigger_energy))
    # q=2 original row contrast y_i = kappa f_i + residual
    q=2;a,g,rho=params(q);x=initial(q,0)
    z=double_individual(double_individual(x,0,a,g),1,a,g)
    rev=double_individual(double_individual(x,1,a,g),0,a,g)
    grp=double_grouped(x,a,g)
    k2=F(q-1,q+1)
    summary={}
    for name,y in [('ascending',z),('descending',rev),('grouped',grp)]:
        C,R=energies(y,q,a,g,rho)
        response=[v*v for v in reads(y,a,g)]
        C_y=[k2*v+(1-k2 if i==0 else 0) for i,v in enumerate(C)]
        # For original y_0, residual is in C_0. Only receiving F_1 is asserted.
        assert sum(C_y)+k2*R==1;n+=1
        summary[name]=dict(f0_to_f1_amplitude=str(f_read(y,1,a,g)),f0_target_response=str(response[1]),
            f0_target_cone=str(C[1]),f0_source_cone=str(C[0]),f0_root_row=str(R),
            y0_target_response=str(k2*response[1]),y0_target_cone=str(C_y[1]),
            y0_source_cone=str(C_y[0]),y0_root_row=str(k2*R))
    assert summary['ascending']['f0_to_f1_amplitude']=='27/32'
    assert summary['descending']['f0_to_f1_amplitude']=='-3/32'
    assert summary['grouped']['f0_to_f1_amplitude']=='3/4'
    n+=3
    # Equal initial cone and F_i energies, opposite coherent signs.
    xs=[]
    for source in range(2):
        y=initial(2,source)
        for i in range(2):
            y=double_individual(y,i,a,g)
        xs.append(y)
    coh={}
    for sign in [1,-1]:
        y=tuple([xs[0][i][j]+sign*xs[1][i][j] for j in range(2)] for i in range(2))
        assert normsq(y,a,g)==2;n+=1
        cone=cone_energy(y,1,2,a,g)/2
        response=f_read(y,1,a,g)**2/2
        # The original row birth contrast residual is fixed by the word.
        # Its F_i residual squared norm is 2/3 - 1/3 = 1/3 at q=2.
        coh[str(sign)]=dict(target_response=str(response),target_cone=str(cone),
            original_birth_pair_target_cone=str((cone+1)/3),
            original_birth_pair_target_response=str(response/3+F(1,6)))
    assert coh['1']['target_response']=='121/128' and coh['-1']['target_response']=='25/512';n+=2
    assert coh['1']['target_cone']=='61/64' and coh['-1']['target_cone']=='53/256';n+=2
    diag=[cone_energy(y,1,2,a,g) for y in xs]
    cross=(F(coh['1']['target_cone'])-F(coh['-1']['target_cone']))/2
    cap=sum(f_read(y,1,a,g)**2 for y in xs)
    det=(1-diag[0])*(1-diag[1])-cross**2
    assert cap==F(509,512) and det==F(5,1024) and all(1-v>0 for v in diag);n+=4
    summary['equal_energy_coherent_inputs']=coh
    summary['ascending_bank_max_response']=str(cap)
    summary['ascending_bank_target_cone_matrix']=[[str(diag[0]),str(cross)],[str(cross),str(diag[1])]]
    summary['ascending_bank_target_cone_I_minus_det']=str(det)
    return n,summary,report

def orthonormal_star(q):
    # Independent Euclidean ambient basis:
    # f coordinates (q) and orthogonalized parent contrast coordinates (q-1).
    # Construct contrast columns by explicit Helmert frame.
    L=np.zeros((q,q-1))
    for k in range(1,q):
        L[:k,k-1]=-1/math.sqrt(k*(k+1))
        L[k,k-1]=k/math.sqrt(k*(k+1))
    t=1/q;s=math.sqrt(1-t*t)
    W=np.vstack((t*L,s*np.eye(q-1)))
    D=W@W.T
    N=2*q-1;I=np.eye(N)
    E=np.zeros((N,N));E[:q,:q]=np.eye(q)
    K=E@D-D@E
    SD=I-2*D
    SE=I-2*E
    A=(SE@SD)@(SE@SD)
    theta=4*math.asin(t)
    Z=-theta/(t*s)*K
    opts=[]
    for order in (list(range(q)),list(reversed(range(q)))):
        B=I.copy()
        for i in order:
            sf=I.copy();sf[i,i]=-1
            T=sf@SD
            B=(T@T)@B
        opts.append(B)
    return I,D,E,K,A,Z,opts

def numerical():
    n=0;worst=0.;rows=[]
    for q in [2,3,4,5,8,12,16,24,32,48]:
        I,D,E,K,A,Z,opts=orthonormal_star(q)
        a,g,rho=params(q);t=1/q
        err=float(np.linalg.norm((A-A.T)/2+4*(1-2*t*t)*K,ord='fro'))
        assert err<1e-12;worst=max(worst,err);n+=1
        err=float(np.linalg.norm(logm(A)-Z,ord='fro'))
        assert err<5e-12;worst=max(worst,err);n+=1
        row=dict(q=q,grouped_norm=float(np.linalg.norm(A-I,2)),grouped_log_norm=float(np.linalg.norm(Z,2)))
        assert abs(row['grouped_log_norm']-4*math.asin(t))<1e-12;n+=1
        for k,B in enumerate(opts):
            err=float(np.linalg.norm(B.T@B-I,ord='fro'))
            assert err<2e-11;worst=max(worst,err);n+=1
            row['sweep_difference_'+str(k)]=float(np.linalg.norm(B-A,2))
            if q>=8:
                assert row['sweep_difference_'+str(k)]<=90/q**2;n+=1
            # Explicit exact recurrence versus independent matrix on each unit f_j.
            for j in range(q):
                y=initial(q,j)
                for i in (range(q) if k==0 else reversed(range(q))):
                    y=double_individual(y,i,a,g)
                expected=np.array([float(v) for v in reads(y,a,g)])
                err=float(np.max(np.abs(B[:q,j]-expected)))
                assert err<2e-12;worst=max(worst,err);n+=q
        rows.append(row)
    return n,worst,rows

if __name__=='__main__':
    n,q2,sweep=exact()
    m,err,mat=numerical()
    print(json.dumps(dict(python=platform.python_version(),numpy=np.__version__,exact_rational_checks=n,
        matrix_numerical_checks=m,max_numerical_residual=err,q2=q2,full_sweep_exact_controls=sweep,
        independent_euclidean_matrix_controls=mat,
        qualification='Exact arithmetic on the proved Gram representation and separate finite Euclidean matrix checks, not Lean or simulation of a native autonomous schedule.'),indent=2))
