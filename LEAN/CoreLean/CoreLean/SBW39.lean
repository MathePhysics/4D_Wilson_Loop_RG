module

public import CoreLean.SBW38

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: covariance of `Z_□`, `𝒵_□` and `𝒵'_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933). Under a gauge transformation
`u` with values in `G^c`:
* `Ncon_gauge_at`, `DeltaS_gauge_at`: `Δ'_𝖺` of a sequence at a site `x` is covariant when either the argument vanishes on
  the block of `y(x)` or the chart conditions hold at `y(x)` at both configurations: the Laplacian is covariant
  (`Lap_gauge`) and the constraint part reads the transports of the block of `y(x)` (`Ad_Wf_gauge`, `Ad_Wf_inv_gauge`);
* `DeltaS_gauge_T`: `Δ'_𝖺` of a sequence under the chart conditions at all its points of `𝐁` (`DeltaS_gauge_comm`,
  `DeltaP_gauge_chart`);
* `Zq_gauge`: `Z_□` on functions vanishing outside `Ω_D^□`, the block of `y(x)` meeting `Ω_D^□` only for `y(x) ∈ □̃⁵`
  (`cubeD_ball`), where the cone condition holds (`qgood_pts_of_cone5`);
* `Z12_gauge`: `𝒵_□` and `𝒵'_□`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The constraint part of `Δ'_𝖺` at a site is covariant** when the argument vanishes on the block of the block
centre, or the chart conditions hold there at both configurations. -/
lemma Ncon_gauge_at (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (w : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T))
    (h : (∀ z ∈ Blk T.toDomSeq (T.toDomSeq.sc (bc T.toDomSeq x)) (bc T.toDomSeq x), w z = 0) ∨
      (SFCov.QChart (hS T) T.mT T.k U (T.toDomSeq.sc (bc T.toDomSeq x))
          (crd T (T.toDomSeq.sc (bc T.toDomSeq x)) (T.ef (bc T.toDomSeq x))) ∧
        SFCov.QChart (hS T) T.mT T.k (U.gauge u) (T.toDomSeq.sc (bc T.toDomSeq x))
          (crd T (T.toDomSeq.sc (bc T.toDomSeq x)) (T.ef (bc T.toDomSeq x))))) :
    Ncon T.toDomSeq (Wf T (U.gauge u)) (fun x => Ad (u x) (w x)) x = Ad (u x) (Ncon T.toDomSeq (Wf T U) w x) := by
  classical
  set y := bc T.toDomSeq x with hyd
  have hy : y ∈ detB T.toDomSeq := bc_mem_detB T x
  have hx : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := mem_blk_bc T x
  suffices hinner : Ad (Wf T (U.gauge u) y x)⁻¹ (avgW T.toDomSeq (Wf T (U.gauge u)) y (fun x => Ad (u x) (w x))) =
      Ad (u x) (Ad (Wf T U y x)⁻¹ (avgW T.toDomSeq (Wf T U) y w)) by
    unfold Ncon
    rw [← hyd, hinner, Ad_smul]
  rcases h with h0 | ⟨hQ, hQ'⟩
  · have hz : ∀ V : Config N (SequenceAverages.N0 T), ∀ g : Site (SequenceAverages.N0 T) → Mat,
        (∀ z ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, g z = 0) → avgW T.toDomSeq (Wf T V) y g = 0 :=
      fun V g hg => by
        rw [avgW_blk T.toDomSeq _ hy]
        refine (congrArg _ (Finset.sum_eq_zero fun z hz => ?_)).trans (smul_zero _)
        rw [hg z hz]; simp [Ad]
    rw [hz _ _ fun z hz => by rw [h0 z hz]; simp [Ad], hz _ _ h0]
    simp [Ad]
  · have ha : avgW T.toDomSeq (Wf T (U.gauge u)) y (fun x => Ad (u x) (w x)) =
        Ad (u y) (avgW T.toDomSeq (Wf T U) y w) := by
      have hs : ∑ z' ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, Ad (Wf T (U.gauge u) y z') (Ad (u z') (w z')) =
          ∑ z' ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, Ad (u y) (Ad (Wf T U y z') (w z')) :=
        Finset.sum_congr rfl fun z' hz' => Ad_Wf_gauge U u hy hz' hQ hQ' (w z')
      simp only [avgW_blk T.toDomSeq _ hy]
      rw [hs, Ad_smul, Ad_sum]
    rw [ha, Ad_Wf_inv_gauge U u hy hx hQ hQ']

/-- **`Δ'_𝖺` at a site is covariant** under the hypothesis of `Ncon_gauge_at`. -/
lemma DeltaS_gauge_at (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (w : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T))
    (h : (∀ z ∈ Blk T.toDomSeq (T.toDomSeq.sc (bc T.toDomSeq x)) (bc T.toDomSeq x), w z = 0) ∨
      (SFCov.QChart (hS T) T.mT T.k U (T.toDomSeq.sc (bc T.toDomSeq x))
          (crd T (T.toDomSeq.sc (bc T.toDomSeq x)) (T.ef (bc T.toDomSeq x))) ∧
        SFCov.QChart (hS T) T.mT T.k (U.gauge u) (T.toDomSeq.sc (bc T.toDomSeq x))
          (crd T (T.toDomSeq.sc (bc T.toDomSeq x)) (T.ef (bc T.toDomSeq x))))) :
    DeltaS T.toDomSeq (U.gauge u) (Wf T (U.gauge u)) (fun x => Ad (u x) (w x)) x =
      Ad (u x) (DeltaS T.toDomSeq U (Wf T U) w x) := by
  have he (V : Config N (SequenceAverages.N0 T)) (g : Site (SequenceAverages.N0 T) → Mat) :
      DeltaS T.toDomSeq V (Wf T V) g x = Lap 1 V g x + Ncon T.toDomSeq (Wf T V) g x := by
    rw [DeltaS_eq, Pi.add_apply, ← LapL_apply T V]
    rfl
  have hL : Lap 1 (U.gauge u) (fun x => Ad (u x) (w x)) x = Ad (u x) (Lap 1 U w x) :=
    congrFun (Lap_gauge 1 U u w) x
  rw [he, he, hL, Ncon_gauge_at T U u w x h, Ad_add]

/-- **`Δ'_𝖺` of a sequence is covariant** under the chart conditions at all its points of `𝐁`. -/
lemma DeltaS_gauge_T (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hYc : SFCov.ChartBoth T U u) (w : Site (SequenceAverages.N0 T) → Mat) :
    DeltaS T.toDomSeq (U.gauge u) (Wf T (U.gauge u)) (fun x => Ad (u x) (w x)) =
      fun x => Ad (u x) (DeltaS T.toDomSeq U (Wf T U) w x) :=
  congrArg (fun P => P w) (SFBounds.DeltaS_gauge_comm T U (U.gauge u) u (SFCov.DeltaP_gauge_chart T U u hYc 1))

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

include hme heM in
/-- The hypothesis of `DeltaS_gauge_at` for `S` at every site, for `w` vanishing outside `Ω_D^□`. -/
lemma Zq_case {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (w : Fine → Mat) (hw : ∀ x, x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM → w x = 0)
    (x : Fine) :
    (∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x), w z = 0) ∨
      (SFCov.QChart (hS S) S.mT S.k U (S.toDomSeq.sc (bc S.toDomSeq x))
          (crd S (S.toDomSeq.sc (bc S.toDomSeq x)) (S.ef (bc S.toDomSeq x))) ∧
        SFCov.QChart (hS S) S.mT S.k (U.gauge u) (S.toDomSeq.sc (bc S.toDomSeq x))
          (crd S (S.toDomSeq.sc (bc S.toDomSeq x)) (S.ef (bc S.toDomSeq x)))) := by
  classical
  by_cases hmeet : ∃ z ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x),
      z ∈ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  · obtain ⟨z, hzB, hzC⟩ := hmeet
    have hy := bc_mem_detB S x
    have hbz : bc S.toDomSeq z = bc S.toDomSeq x := bc_of_mem_blk S.toDomSeq hy hzB
    have hy5 : bc S.toDomSeq x ∈ enl q 5 := by
      have h5 := cubeD_ball hme heM hD (by omega) hq hzC (bc S.toDomSeq z) (by rw [dinf_self'']; exact Nat.zero_le _)
      rwa [hbz] at h5
    exact Or.inr ⟨SFCov.QChart_of_QGood1 _ _ _ hn2 U _ _ _ (qgood_pts_of_cone5 hD hq hQU hy hy5),
      SFCov.QChart_of_QGood1 _ _ _ hn2 (U.gauge u) _ _ _ (qgood_pts_of_cone5 hD hq hQV hy hy5)⟩
  · push_neg at hmeet
    exact Or.inl fun z hz => hw z (hmeet z hz)

include hme heM in
/-- **`Z_□` is covariant** on functions vanishing outside `Ω_D^□`. -/
theorem Zq_gauge {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (w : Fine → Mat) (hw : ∀ x, x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM → w x = 0) :
    Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM (U.gauge u) (fun x => Ad (u x) (w x)) =
      fun x => Ad (u x) (Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U w x) := by
  have hT := DeltaS_gauge_T (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U u
    (chartBoth_cubeT hme heM hD hq he hmM U u hQU hQV) w
  funext x
  have hA := DeltaS_gauge_at S U u w x (Zq_case hme heM hD hq he hn2 U u hQU hQV w hw x)
  have key : ∀ (a a' : Mat) (g g' : Fine → Mat), a' = Ad (u x) a → g' x = Ad (u x) (g x) →
      a' - piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g' x =
        Ad (u x) (a - piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g x) := by
    intro a a' g g' h1 h2
    rw [piD_apply, piD_apply, h1]
    split_ifs
    · rw [h2, Ad_sub]
    · rw [Ad_sub]; simp [Ad]
  exact key _ _ _ _ hA (congrFun hT x)

include hme heM in
/-- **`𝒵_□` and `𝒵'_□` are covariant.** -/
theorem Z12_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (U.gauge u) *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (U.gauge u) *
          Q1op hG hM hR hme heM hD q (U.gauge u) : Op) (fun x => Ad (u x) (f x)) =
      (fun x => Ad (u x) ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op) f x)) ∧
    (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (U.gauge u) *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (U.gauge u) *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (U.gauge u) *
            Q1op hG hM hR hme heM hD q (U.gauge u) : Op) (fun x => Ad (u x) (f x)) =
      (fun x => Ad (u x) ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Q1op hG hM hR hme heM hD q U : Op) f x)) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  have hsupp : ∀ (g : Fine → Mat) (V : Config N (SequenceAverages.N0 S)) x,
      x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM →
      Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g x = 0 :=
    fun g V x hx => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g hx
  have hQ1 := Q1op_gauge hme heM hD hG hq he hnn U u huG hQU hQV f
  have hG1 := cubeGp'_gauge hme heM hD hq he hmM U u hQU hQV (Q1op hG hM hR hme heM hD q U f)
  have hG2 := cubeGp'_gauge hme heM hD hq he hmM U u hQU hQV
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q U f))
  have h1 := (congrArg (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (U.gauge u)
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U.gauge u))
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) hQ1).trans hG1
  have h2 := (congrArg (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (U.gauge u)
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U.gauge u))
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) h1).trans hG2
  have hZ1 := (congrArg (Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM (U.gauge u)) h1).trans
    (Zq_gauge hme heM hD hq he hmM hn2 U u hQU hQV _ (fun x hx => hsupp _ _ x hx))
  have hZ2 := (congrArg (Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM (U.gauge u)) h2).trans
    (Zq_gauge hme heM hD hq he hmM hn2 U u hQU hQV _ (fun x hx => hsupp _ _ x hx))
  refine ⟨?_, ?_⟩
  · rw [Z1_apply hG hM hR hme heM hD hq, Z1_apply hG hM hR hme heM hD hq]
    exact hZ1
  · rw [Z2_apply hG hM hR hme heM hD hq, Z2_apply hG hM hR hme heM hD hq]
    refine (congrArg (fun g => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • g) hZ2).trans ?_
    funext x
    simp only [Pi.smul_apply]
    rw [Ad_smul]

end WalkFamilies
end CoreLean

end
