import CoreLean.BlockFormTorusOperatorPositivity
import CoreLean.WalkClippedVectorPositivity
import CoreLean.WalkVectorDirichletWideLeftL2

/-! The torus positivity proof with the wide-field walk inputs discharged. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom WalkBridge WalkLocal SFBounds SequenceAverages SequenceOperators
  SequenceSymmetry ConcretePairing CompressedInverse PairConcrete SmallFieldBlocks SequenceIndex
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxRecDepth 5600 in
set_option maxHeartbeats 6500000 in
/-- For a real wide gauge field, the checked walk contraction and the
positive local inverses give a positive torus vector operator. -/
theorem torus_vector_positive_of_wide_gauge (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ mW : ℕ, ∃ aW : ℝ, 0 < aW ∧
      ∀ S : SeqDom, S.L = L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
          ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α Set.univ →
          (S.L : ℝ) ^ S.mM * α ≤ aW →
          (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
            (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
          (∀ f : Form1 N (SequenceAverages.N0 S), (∀ i z, f i z ∈ G.lie) →
            ∀ c, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U f c ∈ G.lie) →
          let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
          let Δ := DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S)
          UnitG' S hG d ∧
            ∀ f : Form1 N (SequenceAverages.N0 S), (∀ i z, f i z ∈ G.lie) →
              f ≠ 0 → 0 < (pairForm1 (aC S) (Δ f) f).re := by
  classical
  obtain ⟨mC, eC, wC, _, _, aC₀, _, _, _, haC, _, _, _, hC⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mH, eH, wH, _, _, aH, haH, hHalf⟩ :=
    retained_vector_walk_left_series_and_remainder_l2 G hGc hG hconn L hL
  obtain ⟨mQ, eQ, wQ, _, _, aQ, _, _, _, _, haQ, _, _, _, _, hProj⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mE, _, aE, _, _, haE, _, _, hEl⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mP, _, aP, haP, hPos⟩ := clipped_cube_vector_real_positive G hGc hG hconn L hL
  let m := max (max mC mH) (max mQ (max mE mP))
  let e₀ := max eC (max eH eQ)
  let w := max (max (m + 5) (e₀ + 1)) (max wC (max wH wQ))
  let C := 20 * (L : ℝ) ^ 3
  let aF := min ((1 / 32) / C) (aP / (18 * (L : ℝ) ^ 2 * C))
  let a := min aF (min (min aC₀ aH) (min aQ aE))
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have haF : 0 < aF := lt_min (by positivity) (by positivity)
  refine ⟨w, a, lt_min haF (lt_min (lt_min haC haH) (lt_min haQ haE)), ?_⟩
  intro S hSL hw hR₂₁ hT U hU α hα hreg hsmall hW hQ
  let e := S.mM - 1
  have hm₅ : m + 5 ≤ S.mM := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have he₀ : e₀ + 1 ≤ S.mM := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hw' : max wC (max wH wQ) ≤ S.mM := (le_max_right _ _).trans hw
  have hme : m + 1 ≤ e := by dsimp only [e]; omega
  have heM : e + 1 ≤ S.mM := by dsimp only [e]; omega
  have he : 2 ≤ e := by dsimp only [e]; omega
  have hm₂ : 2 ≤ S.mM := by omega
  have hm₃ : 3 ≤ S.mM := by omega
  have he₄ : 4 ≤ e - m := by dsimp only [e]; omega
  have h₃ : 27 ≤ S.L ^ 3 := Nat.pow_le_pow_left S.three_le_L 3
  have hM : 12 ≤ S.L ^ S.mM :=
    (by omega : 12 ≤ S.L ^ 3).trans (Nat.pow_le_pow_right S.Lpos hm₃)
  have hR : 12 * S.L ≤ S.R := by omega
  have hRe : 21 * L ≤ S.L ^ (e - m) := by
    rw [← hSL]
    calc
      _ ≤ S.L ^ 3 * S.L := Nat.mul_le_mul_right _ (by omega)
      _ = S.L ^ 4 := rfl
      _ ≤ _ := Nat.pow_le_pow_right S.Lpos he₄
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR₂₁
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM from
      (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)))
  let hD : GridDirichlet S hM hR Set.univ := Or.inl rfl
  have hWide : WideDom S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) :=
    fun _ _ _ _ => Set.mem_univ _
  have hn := hn_of_mM S hm₂
  have hReg : S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S Set.univ) := by
    intro j hj c s hs _
    exact hreg j hj c s hs (fun _ _ => Set.mem_univ _)
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let B₀ : Form1 N (SequenceAverages.N0 S) := 0
  have hBc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ nearD S D) :
      B₀ i x ∈ G.lieC := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hB : RegCovFieldOn S (nearD S D) U B₀ 0 := by
    constructor <;> intros <;> simp [B₀, Ad]
  have hBU (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ nearD S D) :
      U i x = expU (Complex.I • B₀ i x) * U i x := by simp [B₀]
  have hCanon (V : Config N (SequenceAverages.N0 S))
      (hV : V = fun i x => expU (Complex.I • truncD S D B₀ i x) * U i x) : V = U := by
    rw [hV]
    funext i x
    simp [truncD, B₀]
  have hsF : (S.L : ℝ) ^ S.mM * α + 0 ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3)) (aP / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    rw [add_zero, hSL]
    exact (by rwa [← hSL] : (L : ℝ) ^ S.mM * α ≤ a).trans (min_le_left _ _)
  obtain ⟨VF, hVF, _, _, _, hβ, _, hβ₀, hβP, hFrames⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hT hRM hD hWide
      U hU hα le_rfl haP hReg B₀ hBc hB U hBU hsF
  have hLocal := hPos S hSL hM hR hme heM he
    (show mP ≤ m by dsimp only [m]; omega) hRe hD hWide U hU _
    hβ (by simpa using hβ₀) (by simpa using hβP)
  have hFrame : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U
        (20 * (S.L : ℝ) ^ (S.mM + 3) * α) 0 := by
    rw [hCanon VF hVF] at hFrames
    simpa using hFrames
  have hLoc := fun q hq => hLocal q hq (hFrame q hq)
  have aC' : (S.L : ℝ) ^ S.mM * α + 0 ≤ aC₀ := by
    rw [add_zero]
    exact hsmall.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have aH' : (S.L : ℝ) ^ S.mM * α + 0 ≤ aH := by
    rw [add_zero]
    exact hsmall.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have aQ' : (S.L : ℝ) ^ S.mM * α + 0 ≤ aQ := by
    rw [add_zero]
    exact hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have aE' : (S.L : ℝ) ^ S.mM * α + 0 ≤ aE := by
    rw [add_zero]
    exact hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨VC, hVC, _, _, hKG, _⟩ := hC S hSL hM hR hme heM hT he
    (show mC ≤ m by dsimp only [m]; omega) (show eC ≤ e by dsimp only [e₀, e] at *; omega)
    (show wC ≤ S.mM by omega) hRe hn hRM hD hWide U α hα hU hReg B₀ hBc 0 le_rfl hB U hBU aC'
  rw [hCanon VC hVC] at hKG
  obtain ⟨VH, hVH, _, _, _, hContract⟩ := hHalf S hSL hM hR hme heM hT he
    (show mH ≤ m by dsimp only [m]; omega) (show eH ≤ e by dsimp only [e₀, e] at *; omega)
    (show wH ≤ S.mM by omega) hRe hn hRM hD hWide U α hα hU hReg B₀ hBc 0 le_rfl hB U hBU aH'
  rw [hCanon VH hVH] at hContract
  obtain ⟨VQ, hVQ, _, _, _, _, hUnits, _⟩ := hProj S hSL hM hR hme heM hT he
    (show mQ ≤ m by dsimp only [m]; omega) (show eQ ≤ e by dsimp only [e₀, e] at *; omega)
    (show wQ ≤ S.mM by omega) hRe hn hRM hD hWide U α hα hU hReg B₀ hBc 0 le_rfl hB U hBU aQ'
  rw [hCanon VQ hVQ] at hUnits
  obtain ⟨VE, hVE, _, _, _, hElliptic⟩ := hEl S hSL hM hR hme heM hT he
    (show mE ≤ m by dsimp only [m]; omega) hRe hRM hD hWide U α hα hU hReg B₀ hBc 0 le_rfl hB U hBU aE'
  rw [hCanon VE hVE] at hElliptic
  have hKq (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dq := scalarCubeDir hM hR hme heM hD q
    have heq : vectorCubeOp hM hR hme heM hD hG U q =
        DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dq
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') := by
      unfold vectorCubeOp
      exact dite_eq_left hq
    rw [heq]
    exact (hElliptic q hq).2.2.1
  have hRMq (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hL' : T.L = L := hSL
    have hR' : T.R = S.L ^ (e - m) := rfl
    have h₂ : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h₂.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  exact ⟨hUnits.1, torus_vector_operator_positive_of_walk S hGc hG hM hR hm₂ hme heM
    hD hRM₂ hn hRMq U hU hW hQ hKq hLoc hUnits.1 hUnits.2 hKG hContract⟩

end CoreLean.BlockFormDirichlet
