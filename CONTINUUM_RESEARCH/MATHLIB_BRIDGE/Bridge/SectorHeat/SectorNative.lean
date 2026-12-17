import Bridge.SectorHeat.SectorCylinders
import Bridge.SectorHeat.BoundaryHeatNative
import Bridge.SkewGauge5.SkewGaugeNativePort
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorNative.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorNative.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TField ListOps
open CNNAComparison
open scoped BigOperators

namespace CL36Sector

noncomputable section

def nativeWord (q : TreeN) : (n : TreeN) →
    Prefix (IndexPort.count q) (IndexPort.count n) → Word (Child q)
    | [], _ => []
    | _ :: n, a => IndexPort.decode (a (Fin.last (IndexPort.count n))) ::
        nativeWord q n (fun i => a i.castSucc)

theorem nativeWord_depth (q n : TreeN) (a : Prefix (IndexPort.count q) (IndexPort.count n)) :
    Word.depth (nativeWord q n a) = n := by
    induction n with
    | nil => rfl
    | cons c n ih =>
        cases c
        change TreeN.succ (Word.depth (nativeWord q n (fun i => a i.castSucc))) = TreeN.succ n
        rw [ih]

def nativeCell (q n : TreeN) (a : Prefix (IndexPort.count q) (IndexPort.count n)) :
    OmegaCylinderLevel q n := ⟨nativeWord q n a,nativeWord_depth q n a⟩

theorem nativeWord_restrict_succ (q n : TreeN) (x : Path (IndexPort.count q)) :
    nativeWord q (TreeN.succ n) (restrictPrefix (IndexPort.count q) (IndexPort.count (TreeN.succ n)) x) =
      IndexPort.decode (x (IndexPort.count n)) ::
        nativeWord q n (restrictPrefix (IndexPort.count q) (IndexPort.count n) x) := rfl

theorem nativeWord_bijective (q n : TreeN) : Function.Bijective (nativeCell q n) := by
    constructor
    · induction n with
      | nil =>
          intro a b _
          funext i
          exact Fin.elim0 i
      | cons c n ih =>
          intro a b h
          have hh := congrArg Subtype.val h
          change IndexPort.decode (a (Fin.last (IndexPort.count n))) ::
              nativeWord q n (fun i => a i.castSucc) =
            IndexPort.decode (b (Fin.last (IndexPort.count n))) ::
              nativeWord q n (fun i => b i.castSucc) at hh
          have hl := (List.cons.inj hh).1
          have ht := (List.cons.inj hh).2
          have he : (fun i : Fin (IndexPort.count n) => a i.castSucc) =
                (fun i : Fin (IndexPort.count n) => b i.castSucc) := ih (Subtype.ext ht)
          have hlast : a (Fin.last (IndexPort.count n)) = b (Fin.last (IndexPort.count n)) :=
            (IndexPort.encode_decode _).symm.trans ((congrArg IndexPort.encode hl).trans
              (IndexPort.encode_decode _))
          funext i
          exact Fin.lastCases hlast (congrFun he) i
    · induction n with
      | nil =>
          rintro ⟨w,hw⟩
          cases w with
          | nil => exact ⟨fun i => Fin.elim0 i,rfl⟩
          | cons a w => contradiction
      | cons c n ih =>
          cases c
          rintro ⟨w,hw⟩
          cases w with
          | nil => contradiction
          | cons a w =>
              have ht : Word.depth w = n := List.cons.inj hw |>.2
              obtain ⟨p,hp⟩ := ih ⟨w,ht⟩
              refine ⟨Fin.snoc p (IndexPort.encode a),Subtype.ext ?_⟩
              let z : Prefix (IndexPort.count q) (IndexPort.count n + 1) := Fin.snoc p (IndexPort.encode a)
              change IndexPort.decode (z (Fin.last (IndexPort.count n))) ::
                nativeWord q n (fun i => z i.castSucc) = a :: w
              unfold z
              rw [Fin.snoc_last,IndexPort.decode_encode]
              have htail : (fun i : Fin (IndexPort.count n) => Fin.snoc
                  (α := fun _ : Fin (IndexPort.count n + 1) => Fin (IndexPort.count q))
                  p (IndexPort.encode a) i.castSucc) = p := by
                funext i
                rw [Fin.snoc_castSucc]
              rw [htail]
              exact congrArg (List.cons a) (congrArg Subtype.val hp)

theorem nativeWord_eval_sum (q n : TreeN) (f : Word (Child q) → QStar) :
    rationalValue (omegaWordLevelSum q n f) =
      ∑ a : Prefix (IndexPort.count q) (IndexPort.count n), rationalValue (f (nativeWord q n a)) := by
    induction n generalizing f with
    | nil =>
        let a : Prefix (IndexPort.count q) 0 := fun i => Fin.elim0 i
        have h : (Finset.univ : Finset (Prefix (IndexPort.count q) 0)) = {a} := by
            ext b
            exact iff_of_true (Finset.mem_univ b) (Finset.mem_singleton.mpr (funext fun i => Fin.elim0 i))
        change rationalValue (f []) = ∑ b : Prefix (IndexPort.count q) 0, rationalValue (f [])
        rw [h,Finset.sum_singleton]
    | cons c n ih =>
        cases c
        change rationalValue (omegaWordLevelSum q (TreeN.succ n) f) =
          ∑ a : Prefix (IndexPort.count q) (IndexPort.count n + 1),
              rationalValue (f (nativeWord q (TreeN.succ n) a))
        rw [omegaWordLevelSum_succ_front,ih]
        simp only [CNNAComparison.SkewGauge5.sumC_real]
        let Q := IndexPort.count q
        let d := IndexPort.count n
        let g (a : Prefix Q (d+1)) := rationalValue (f (nativeWord q (TreeN.succ n) a))
        have h (z : Fin Q × Prefix Q d) :
            g (Fin.snocEquiv (fun _ : Fin (d+1) => Fin Q) z) =
              rationalValue (f (IndexPort.decode z.1 :: nativeWord q n z.2)) := by
            let a : Prefix Q (d+1) := Fin.snoc z.2 z.1
            change rationalValue (f (IndexPort.decode (a (Fin.last d)) ::
              nativeWord q n (fun i => a i.castSucc))) = _
            unfold a
            rw [Fin.snoc_last]
            have hh : (fun i : Fin d => Fin.snoc (α := fun _ : Fin (d+1) => Fin Q)
                z.2 z.1 i.castSucc) = z.2 := by
                funext i
                rw [Fin.snoc_castSucc]
            rw [hh]
        have he := (Fin.snocEquiv (fun _ : Fin (d+1) => Fin Q)).sum_comp g
        rw [Fintype.sum_prod_type] at he
        simp only [h] at he
        rw [Finset.sum_comm]
        exact he

noncomputable def nativeCylinderL2 (q n : TreeN) [NeZero (IndexPort.count q)]
    (f : OmegaCylinderLevelData q n) : SectorL2 (IndexPort.count q) :=
    cylinderL2 (IndexPort.count q) (IndexPort.count n) (fun a => rationalValue (f (nativeCell q n a)))

theorem count_eq_port (n : TreeN) : CNNAComparison.count n = IndexPort.count n := by
    induction n with
    | nil => rfl
    | cons c n ih =>
        change CNNAComparison.count n + 1 = IndexPort.count n + 1
        rw [ih]

theorem nativeCylinderL2_exact_pair (q n : TreeN) [NeZero (IndexPort.count q)]
    (hq : (𝟘 : QStar) < natCast q) (f g : OmegaCylinderLevelData q n) :
    inner ℝ (nativeCylinderL2 q n f) (nativeCylinderL2 q n g) =
      rationalValue (omegaCylinderLevelPair q n f g) := by
    rw [nativeCylinderL2,nativeCylinderL2,cylinderL2_inner,omegaCylinderLevelPair,
        omegaCylinderPair,rational_mul,CNNAComparison.boundary_native_cylinder_mass q n hq,
        nativeWord_eval_sum,count_eq_port q,count_eq_port n]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have haa := nativeWord_depth q n a
    rw [rational_mul,omegaCylinderLevelExtend,omegaCylinderLevelExtend,dite_eq_left haa,
        dite_eq_left haa]
    rfl

theorem nativeCylinderL2_refine (q n : TreeN) [NeZero (IndexPort.count q)]
    (f : OmegaCylinderLevelData q n) :
    nativeCylinderL2 q (TreeN.succ n) (omegaCylinderLevelLift q n f) = nativeCylinderL2 q n f := by
    unfold nativeCylinderL2 cylinderL2
    congr 1
    ext x
    rw [cylinderFunction_apply,cylinderFunction_apply]
    change rationalValue (omegaCylinderLiftOne (omegaCylinderLevelExtend q n f)
        (nativeWord q (TreeN.succ n) (restrictPrefix (IndexPort.count q)
          (IndexPort.count (TreeN.succ n)) x))) = _
    rw [nativeWord_restrict_succ,omegaCylinderLiftOne]
    change rationalValue (omegaCylinderLevelExtend q n f
      (nativeWord q n (restrictPrefix (IndexPort.count q) (IndexPort.count n) x))) = _
    rw [omegaCylinderLevelExtend,dite_eq_left (nativeWord_depth q n _)]
    rfl

end
end CL36Sector
