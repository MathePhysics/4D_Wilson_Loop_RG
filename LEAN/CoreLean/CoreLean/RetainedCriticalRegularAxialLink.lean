module

public import CoreLean.RetainedMinimalOrbitCover
public import CoreLean.RetainedCriticalRegularCoverLinks

@[expose] public section

/-! The link bound in each two-block region of the observation gauge. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths LatticeKappa RetainedGauge BoxGeometry AxialStraightLattice LevelsBridge
  MultiscaleAverages SeqDom SequenceAverages RetainedInteriorStraddling RelativeAverage Metric BlockPaths
open WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem observation_axial_scale (S : SeqDom) {t : ℕ} (ht : 1 ≤ t) (α : ℝ) :
    ((S.L : ℝ)^2 * α) * (((S.L : ℝ)^2)⁻¹)^t =
      α * (a0 S / sp S.L S.k (t - 1))^2 := by
  have hp : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have ha := (a0_pos S).ne'
  have ht' : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  have hPow : (((S.L : ℝ)^2)⁻¹)^t =
      (((S.L : ℝ)^2)⁻¹)^(t - 1) * (((S.L : ℝ)^2)⁻¹) := by
    exact (congrArg (fun n => (((S.L : ℝ)^2)⁻¹)^n) ht').trans (pow_succ _ _)
  rw [hPow, ← inv_pow, ← pow_mul, Nat.mul_comm 2 (t - 1), pow_mul]
  have hRatio : a0 S / sp S.L S.k (t - 1) = ((S.L : ℝ)^(t - 1))⁻¹ := by
    change a0 S / ((S.L : ℝ)^(t - 1) * a0 S) = _
    rw [div_mul_eq_div_div, div_right_comm, div_self ha, one_div]
  rw [hRatio, inv_pow]
  calc
    _ = ((S.L : ℝ)^2 * (((S.L : ℝ)^2)⁻¹)) * (α * (((S.L : ℝ)^(t - 1))⁻¹)^2) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul]

/-- The checked axial-straight estimate on the physical observation
field. Nearby fine and intermediate links have the single, common
bound from the manuscript. -/
theorem critical_regular_observation_region_link_bound_on (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cs : ℝ, 0 < cs ∧
    ∀ (S T : SeqDom), S.L = L → ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (t : ℕ) (_ht : 1 ≤ t) (_htk : t ≤ T.k)
    (w : Site (SequenceAverages.N0 T) → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ α δ : ℝ, 0 ≤ α → (L : ℝ)^2 * α ≤ cs → 0 ≤ δ → IsGField G U →
    ∀ (Z : Set Torus[S]), RetainedBaseFieldBounds hG (S.ef ⁻¹' Z) U α →
    ∀ (z : Torus[S]) (D : ℝ), 2 ≤ D →
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω (t - 1) →
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ Z →
    let red := criticalRegularSequenceReduction S T hL hk hm
    let W : Cfg[T] := Config.gauge (fun i x => U i (red 0 x)) w
    (∀ j < t, ∀ y : Level[T, j + 1],
      levelPoint S (j + 1) (red (j + 1) y) ∈ closedBall z (D * sp S.L S.k t) →
      ∀ p : Pts (hS T), trans (averaged T W j) (up (hS T) T.mT T.k j y) (hS T) p = 1) →
    ∀ (i : Fin 4) (c : CoverSite),
    dist (levelPoint S t (reduceCover (nn (hS S) S.mT S.k t) c)) z ≤ (D - 2) * sp S.L S.k t →
    (‖(averaged T W t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) →
    ∀ j < t, ∀ k (x : Level[T, j]),
      let R := Reg (hS T) t i j (baseOf (hS T) T.mT T.k c t j)
      x ∈ R → x + unit _ k ∈ R →
      ‖(averaged T W j k x : Mat) - 1‖ ≤ max 1 (4 * (59 * Real.sqrt N)) * ((L : ℝ)^2 * α) + δ := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  obtain ⟨cs, hcs, hLower⟩ := critical_regular_lower_link G hGc h hh
  refine ⟨cs, hcs, ?_⟩
  intro S T hSL hL hk hm U t ht htk w hw α δ hα hαcs hδ hU Z hReg z D hD hBall hBallZ red W hAx i c hc hcTop
  have hST : hS T = h := by rw [hS, ← hL, hSL]
  have hLT : T.L = L := hL.symm.trans hSL
  have hK : (((2 * hS T + 1 : ℕ) : ℝ)^2)⁻¹ = (((L : ℝ)^2)⁻¹) := by rw [← L_eq T, hLT]
  let base := baseOf (hS T) T.mT T.k c t
  have hLocal (j : ℕ) (hj : j ≤ t) (x : Level[T, j]) (hx : x ∈ Reg (hS T) t i j (base j)) :
      dist (levelPoint S j (red j x)) z ≤ D * sp S.L S.k t := by
    obtain ⟨v, hv, hBox, rfl⟩ := hx
    have h := critical_regular_cover_region_distance S T hL hk hm t j hj htk i c v hv hBox
    exact (dist_triangle _ _ z).trans ((add_le_add h hc).trans_eq (by ring))
  have hFine (x : Site (SequenceAverages.N0 T)) (hx : x ∈ Reg (hS T) t i 0 (base 0)) :
      red 0 x ∈ (S.ef ⁻¹' Z) ∩ S.toDomSeq.Ω (t - 1) := by
    have h : S.ef (red 0 x) ∈ closedBall z ((D + 2) * sp S.L S.k t) :=
      Metric.mem_closedBall.mpr ((hLocal 0 (Nat.zero_le _) x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Lattices.sp_pos S.Lpos t).le))
    exact ⟨hBallZ h, S.mem_toDomSeq_Ω.mpr (hBall h)⟩
  let V : Cfg[T] := fun i x => U i (red 0 x)
  have hWG : IsGField G W := fun i x => G.carrier.mul_mem
    (G.carrier.mul_mem (hw _) (hU i _)) (G.carrier.inv_mem (hw _))
  have hP : BlockHolonomies.PlaqBoundHS W (Reg (hS T) t i 0 (base 0))
      (((L : ℝ)^2 * α) * ((((2 * hS T + 1 : ℕ) : ℝ)^2)⁻¹)^t) := by
    intro k ν x hx
    have hEq : ((L : ℝ)^2 * α) * ((((2 * hS T + 1 : ℕ) : ℝ)^2)⁻¹)^t =
        α * (a0 S / sp S.L S.k (t - 1))^2 := by
      rw [hK, ← hSL]
      exact observation_axial_scale S ht α
    rw [hEq]
    have hStep (y : Site (SequenceAverages.N0 T)) (d : Fin 4) :
        red 0 (y + unit _ d) = red 0 y + unit _ d :=
      critical_regular_sequence_reduction_unit S T hL hk hm 0 y d
    have hPlaq : plaq V k ν x = plaq U k ν (red 0 x) := by
      simp only [V, plaq_eq, hStep]
    change hs ((plaq (V.gauge w) k ν x : Mat) - 1) ≤ _
    rw [plaq_gauge, hPlaq]
    change hs (Ad (w x) (plaq U k ν (red 0 x) : Mat) - 1) ≤ _
    rw [Ad_sub_one, GaugeGroup.hs_Ad (hw x)]
    have htS : t ≤ S.k := htk.trans_eq hk.symm
    apply (hReg (t - 1) ((Nat.sub_le _ _).trans htS)).1 k ν _
    refine ⟨hFine _ hx.1, ?_, ?_, ?_⟩
    · rw [← hStep]; exact hFine _ hx.2.1
    · rw [← hStep]; exact hFine _ hx.2.2.1
    · rw [← hStep, ← hStep]; exact hFine _ hx.2.2.2
  have hAx' (j : ℕ) (hj : j < t) (v : CoverSite)
      (hv : Lat (Lz (hS T)) (j + 1) v) (hBox : InB (Lz (hS T)) t i v) (p : Pts (hS T)) :
      trans (averaged T W j) (img (hS T) (base j) j v) (hS T) p = 1 := by
    let y := img (hS T) (base (j + 1)) (j + 1) v
    have hy : y ∈ Reg (hS T) t i (j + 1) (base (j + 1)) := ⟨v, hv, hBox, rfl⟩
    rw [← up_img (hS T) T.mT T.k base j (hj.trans_le htk)
      (base_up (hS T) T.mT T.k c t j hj (hj.trans_le htk)) v hv]
    exact hAx j hj y (Metric.mem_closedBall.mpr (hLocal (j + 1) hj y hy)) p
  have hTop : base t = reduceCover (nn (hS T) T.mT T.k t) c := by
    funext j
    simp [base, baseOf, reduceCover]
  rw [← hST] at hLower
  have hResult := hLower T.mT T.k t T.one_le_mT ht htk i c W ((L : ℝ)^2 * α) δ
      (mul_nonneg (sq_nonneg _) hα) hαcs hδ (fun b _ _ => hWG.val_mem b) hP hAx'
      (by change ‖(averaged T W t i (base t) : Mat) - 1‖ ≤ δ; rwa [hTop])
  exact hResult

theorem critical_regular_observation_region_link_bound (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cs : ℝ, 0 < cs ∧
    ∀ (S T : SeqDom), S.L = L → ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (t : ℕ) (_ht : 1 ≤ t) (_htk : t ≤ T.k)
    (w : Site (SequenceAverages.N0 T) → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ α δ : ℝ, 0 ≤ α → (L : ℝ)^2 * α ≤ cs → 0 ≤ δ → RegularField S hG U α →
    ∀ (z : Torus[S]) (D : ℝ), 2 ≤ D →
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω (t - 1) →
    let red := criticalRegularSequenceReduction S T hL hk hm
    let W : Cfg[T] := Config.gauge (fun i x => U i (red 0 x)) w
    (∀ j < t, ∀ y : Level[T, j + 1],
      levelPoint S (j + 1) (red (j + 1) y) ∈ closedBall z (D * sp S.L S.k t) →
      ∀ p : Pts (hS T), trans (averaged T W j) (up (hS T) T.mT T.k j y) (hS T) p = 1) →
    ∀ (i : Fin 4) (c : CoverSite),
    dist (levelPoint S t (reduceCover (nn (hS S) S.mT S.k t) c)) z ≤ (D - 2) * sp S.L S.k t →
    (‖(averaged T W t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) →
    ∀ j < t, ∀ k (x : Level[T, j]),
      let R := Reg (hS T) t i j (baseOf (hS T) T.mT T.k c t j)
      x ∈ R → x + unit _ k ∈ R →
      ‖(averaged T W j k x : Mat) - 1‖ ≤ max 1 (4 * (59 * Real.sqrt N)) * ((L : ℝ)^2 * α) + δ := by
  obtain ⟨cs, hcs, h⟩ := critical_regular_observation_region_link_bound_on G hG hGc L hL₀
  refine ⟨cs, hcs, ?_⟩
  intro S T hSL hL hk hm U t ht htk w hw α δ hα hSmall hδ hReg z D hD hBall
  have hReg' := retained_base_bounds_of_regular hG S U hα hReg
  exact h S T hSL hL hk hm U t ht htk w hw α δ hα hSmall hδ hReg.1 Set.univ
    (by simpa only [Set.preimage_univ] using hReg') z D hD hBall (Set.subset_univ _)

end

end CoreLean.RetainedVariational
