module

public import CoreLean.WilsonLoop.Core.LumpedFamilyCell
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance
public import CoreLean.WilsonLoop.Core.LumpedFamilyFar
public import CoreLean.WilsonLoop.Core.StepPolymerBounds
public import CoreLean.WilsonLoop.Core.LumpedOscillationDisc

/-!
# The first regular family in the old region

Core (`BALABAN_CORE.tex`), `def:lower-cells` and
`lem:lumped-oscillation`(6). The layer of a regular domain can exceed
that of its base cell. In that case separation of the layers takes
the place of the lower bound on the size from the cell reach.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

namespace LumpedOscillation

variable {C : CubeSystem} {n j l : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {b : (C.pi j hj).Idx} {z : (C.cells j hj).Idx}

/-- The scale ratio of a far domain to its highest layer is at most
`8 L² (1 + d)`, with `d` its linear size. -/
theorem pow_far_layer (hs : ℓ.Separated) (hj₁ : 1 ≤ j) (hjn : j ≤ n)
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b))
    {Y : Finset (C.pi j hj).Idx} (hY : Y ∈ ℓ.farDomains hj b z)
    (hl : ℓ.layerIndex ((C.pi j hj).unionSites Y) j = l) :
    (C.L : ℝ) ^ (l - j) ≤ 8 * (C.L : ℝ) ^ 2 * (1 + (C.pi j hj).linSize Y) := by
  have hL := C.L_pos
  have hL' : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 hL
  obtain ⟨hdom,hd⟩ := mem_filter.1 hY
  have hsize : (ℓ.cellReach hj b : ℝ) ≤ (C.pi j hj).linSize Y := (not_le.1 hd).le
  by_cases h : l ≤ ℓ.cellLayer hj b + 1
  · have he : C.L ^ (l - j) ≤ 8 * C.L ^ 2 * (1 + ℓ.cellReach hj b) := by
      have hx : C.L ^ (ℓ.cellLayer hj b - j - 1) ≤ 8 * (1 + ℓ.cellReach hj b) := by
        rw [cellReach]
        split_ifs with hh
        · omega
        · rw [show ℓ.cellLayer hj b - j - 1 = 0 by omega,pow_zero]
          decide
      calc
        _ ≤ C.L ^ (2 + (ℓ.cellLayer hj b - j - 1)) := Nat.pow_le_pow_right hL (by omega)
        _ ≤ _ := by rw [pow_add,mul_comm 8 (C.L ^ 2),mul_assoc]; gcongr
    refine le_trans (b := 8 * (C.L : ℝ) ^ 2 * (1 + ℓ.cellReach hj b : ℝ)) ?_ ?_
    · exact_mod_cast he
    · gcongr
  have hln : l ≤ n := by
    rw [← hl]
    exact max_le (ℓ.topLayer_le _) hjn
  have hb : b ∈ Y := by
    have hmem := mem_unionSites.1 (mem_pointsIn.1 (mem_filter.1 hdom).2.1)
    rwa [mem_sites.1 (mem_pointsIn.1 hz)] at hmem
  have hbj : j ≤ ℓ.cellLayer hj b := by
    have hy : (C.pi j hj).centre b ∈ (C.pi j hj).unionSites Y :=
      mem_unionSites.2 (by rwa [cubeOf_centre])
    exact le_of_not_gt fun he ↦ centre_notMem_Ω he
      (ℓ.Λ_subset_Ω _ ((mem_filter.1 hdom).2.2 hy))
  have htop : l ≤ ℓ.topLayer ((C.pi j hj).unionSites Y) :=
    (le_max_iff.1 hl.ge).resolve_right (by omega)
  obtain ⟨x,hx,hΩ⟩ : ∃ x ∈ (C.pi j hj).unionSites Y, x ∈ ℓ.Ω l := by
    by_contra! hn
    have he : ℓ.topLayer ((C.pi j hj).unionSites Y) ≤ l - 1 := by
      refine Finset.sup_le fun i hi ↦ ?_
      change i ≤ _
      by_contra! hi'
      obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.1 (mem_filter.1 hi).2
      exact hn x hx (antitone_nat_of_succ_le ℓ.Ω_succ_subset (by omega) hx')
    omega
  have hzZ : (C.pi j hj).centre b ∈ ℓ.Z (l - 1) :=
    ℓ.compl_Ω_subset_Z _ (mem_compl.2 (centre_notMem_Ω (by omega)))
  have hdist := hs (l - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ l by omega)] at hdist
  have h₁ := hdist x hΩ _ hzZ
  have h₂ : 8 * C.M * C.L ^ l ≤ dinf x ((C.pi j hj).centre b) :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < C.R l from pow_pos hL _))).trans
      (h₁.trans (Nat.sub_le _ _))
  have h₃ := dinf_le_linSize (g := C.pi j hj) (Cubes.mem_domains.1 (mem_filter.1 hdom).1)
    (mem_unionSites.1 hx) (y := (C.pi j hj).centre b) (by rwa [cubeOf_centre])
  rw [C.pi_side] at h₃
  have h₄ : (8 : ℝ) * C.L ^ (l - j) * (C.M * C.L ^ j : ℕ) ≤ dinf x ((C.pi j hj).centre b) := by
    rw [show 8 * C.M * C.L ^ l = 8 * C.L ^ (l - j) * (C.M * C.L ^ j) by
      rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel (by omega : j ≤ l)]] at h₂
    exact_mod_cast h₂
  have h₅ := le_of_mul_le_mul_right (h₄.trans h₃)
    (show (0 : ℝ) < (C.M * C.L ^ j : ℕ) by
      exact_mod_cast Nat.mul_pos (pow_pos hL _) (pow_pos hL _))
  have h₆ := linSize_nonneg (g := C.pi j hj) Y
  have h₇ := one_le_pow₀ hL' (n := 2)
  refine le_trans (b := 8 * 1 * (1 + (C.pi j hj).linSize Y)) ?_ ?_
  · linarith only [h₅,h₆]
  · gcongr

/-- The sum of the exponential weights at one base point for a
fixed counting layer. One unit of the rate pays for five powers
of the ratio of the spacings. -/
theorem sum_regular_at_base (hs : ℓ.Separated) (hj₁ : 1 ≤ j) (hjn : j ≤ n)
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b))
    {I : Finset (Finset (C.pi j hj).Idx)}
    (hI : ∀ Y ∈ I, Y ∈ ℓ.farDomains hj b z ∧ ℓ.layerIndex ((C.pi j hj).unionSites Y) j = l)
    {κ : ℝ} (hκ : kappaC + 1 ≤ κ) :
    ∑ Y ∈ I, Real.exp (-κ * (C.pi j hj).linSize Y) ≤
      ((8 * (C.L : ℝ) ^ 2) ^ 5 * polyExpSup 5 1 * PolymerGrid.D7) *
        (((C.L : ℝ) ^ (l - j))⁻¹) ^ 5 := by
  let g := C.pi j hj
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hB := one_le_polyExpSup 5 (show (0 : ℝ) < 1 by norm_num)
  have hsum : ∑ Y ∈ I, Real.exp (-((κ - 1) * g.linSize Y)) ≤ PolymerGrid.D7 := by
    refine le_trans ?_ (g.sum_exp_neg_linSize_le_D7 (le_sub_iff_add_le.2 hκ)
      (g.cubeOf ((C.cells j hj).centre z)))
    refine sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ ?_) fun _ _ _ ↦ (Real.exp_pos _).le
    obtain ⟨h₁,h₂,_⟩ := mem_filter.1 (mem_filter.1 (hI Y hY).1).1
    exact mem_filter.2 ⟨h₁,mem_unionSites.1 (mem_pointsIn.1 h₂)⟩
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (by positivity) (zero_le_one.trans hB)))
  rw [mul_sum]
  refine sum_le_sum fun Y hY ↦ ?_
  obtain ⟨hd,hl⟩ := hI Y hY
  have he := pow_far_layer hs hj₁ hjn hz hd hl
  have hpoly := one_add_pow_mul_exp_le_polyExpSup 5 one_pos (linSize_nonneg (g := g) Y)
  calc
    _ ≤ Real.exp (-κ * g.linSize Y) * (8 * (C.L : ℝ) ^ 2 * (1 + g.linSize Y)) ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 5) (Real.exp_pos _).le
    _ = (8 * (C.L : ℝ) ^ 2) ^ 5 * ((1 + g.linSize Y) ^ 5 * Real.exp (-(1 * g.linSize Y))) *
        Real.exp (-((κ - 1) * g.linSize Y)) := by
      rw [show -κ * g.linSize Y = -(1 * g.linSize Y) + -((κ - 1) * g.linSize Y) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly (by positivity)) (Real.exp_pos _).le

/-- The sum of the bounds of the far domains of the first family in
one comparison layer. `I` can be restricted to those domains whose
reading sets are inside the body and below the size cutoff in (6). -/
theorem sum_regular_layer {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hs : ℓ.Separated) (hX : ℓ.IsSmallOld P X) (hl : l ≤ P.oldOrder n)
    (S : ∀ i : Fin n, Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx)
    (hS : ∀ i, ∀ b ∈ S i, i.val + 1 ≤ l ∧ (C.pi (i + 1) (ℓ.succ_le_k i)).centre b ∈
      ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    (I : ∀ i : Fin n, (C.pi (i + 1) (ℓ.succ_le_k i)).Idx →
      (C.cells (i + 1) (ℓ.succ_le_k i)).Idx → Finset (Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx))
    (hI : ∀ i, ∀ b ∈ S i, ∀ z ∈ (C.cells (i + 1) (ℓ.succ_le_k i)).pointsIn
      ((C.pi (i + 1) (ℓ.succ_le_k i)).sites b), ∀ Y ∈ I i b z,
      Y ∈ ℓ.farDomains (ℓ.succ_le_k i) b z ∧
      ℓ.layerIndex ((C.pi (i + 1) (ℓ.succ_le_k i)).unionSites Y) (i + 1) = l)
    {κ : ℝ} (hκ : kappaC + 1 ≤ κ) :
    ∑ i, ∑ b ∈ S i, ∑ z ∈ (C.cells (i + 1) (ℓ.succ_le_k i)).pointsIn
      ((C.pi (i + 1) (ℓ.succ_le_k i)).sites b), ∑ Y ∈ I i b z,
        Real.exp (-κ * (C.pi (i + 1) (ℓ.succ_le_k i)).linSize Y) ≤
      ((8 * (C.L : ℝ) ^ 2) ^ 5 * polyExpSup 5 1 * PolymerGrid.D7) *
      ((100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
        (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) * C.M ^ 4 * (1 / (1 - (C.L : ℝ) ^ (-(1 : ℝ))))) := by
  have h₇ := PolymerGrid.D7_pos
  have hB := (zero_le_one.trans (one_le_polyExpSup 5 (show (0 : ℝ) < 1 by norm_num)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_cell_layer hX one_pos hl S hS) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun b hb ↦ ?_
  have hcard : #((C.cells (i + 1) (ℓ.succ_le_k i)).pointsIn
      ((C.pi (i + 1) (ℓ.succ_le_k i)).sites b)) = C.M ^ 4 := by
    rw [← unionSites_singleton,card_pointsIn_unionSites (C.cells_side_dvd_pi _),
      card_singleton,one_mul,CubeSystem.pi_side,Scales.cells_side,Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  refine (sum_le_sum fun z hz ↦ sum_regular_at_base (j := i.val + 1) hs (Nat.succ_pos _) i.2 hz (hI i b hb z hz) hκ).trans_eq ?_
  rw [sum_const,hcard,nsmul_eq_mul,Nat.cast_pow,oldCellWeight,
    show (4 : ℝ) + 1 = (5 : ℕ) by norm_num,Real.rpow_natCast]
  ring

/-- The large domains of either regular family. Summing over the
base points costs one unit of the rate by `eq:domain-sum`. The
individual bounds are `IsRegular.norm_le` and `IsRegularAlong.norm_le`
at the two endpoints. -/
theorem forSmall_far_regular (D : ThresholdData) {L : ℕ} (hL : 1 < L) (M : ℕ)
    {E₀ ε : ℝ} (hE₀ : 0 ≤ E₀) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → C.M = M → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P X →
      ∀ N₀, s.IsDepth D C n N₀ P.depth → ∀ κ : ℝ, kappaC + 2 ≤ κ →
      ∀ (S : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx))
        (I : ∀ j : Fin n, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx →
          Finset (C.cells (j + 1) (ℓ.succ_le_k j)).Idx)
        (v : ∀ j : Fin n, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx →
          (C.cells (j + 1) (ℓ.succ_le_k j)).Idx → ℂ),
      (∀ j, ∀ Y ∈ S j, Y ∈ ℓ.domainsIn (ℓ.bodyDomain X 0) j ∧ j.val + 1 ≤ P.oldOrder n ∧
        (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (j + 1)) / 2 ≤
          (C.pi (j + 1) (ℓ.succ_le_k j)).linSize Y ∧
        ∀ z ∈ I j Y, z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
          ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites Y) ∧
          ‖v j Y z‖ ≤ 2 * E₀ * Real.exp (-κ * (C.pi (j + 1) (ℓ.succ_le_k j)).linSize Y)) →
      ‖∑ j, ∑ Y ∈ S j, ∑ z ∈ I j Y, v j Y z‖ ≤ ε := by
  have hb : 0 ≤ 2 ^ 9 * (M : ℝ) ^ 4 * (2 * E₀) := by positivity
  refine (forSmall_far_body D hL hb hε).mono ?_
  intro s C H hCL hm n ℓ P X hX N₀ hd κ hκ S I v hv
  refine H hCL hX N₀ hd (κ - 1) (by linarith only [hκ]) S
    (fun j Y ↦ ∑ z ∈ I j Y, v j Y z) ?_
  intro j Y hY
  obtain ⟨hdom,hj,hsize,hz⟩ := hv j Y hY
  have h₁ := (mem_domainsIn.1 hdom).1
  refine ⟨h₁,unionSites_subset_of_mem_domainsIn hdom,?_,?_⟩
  · rw [bodyFarSize,ite_eq_left hj,div_mul_eq_mul_div]
    exact hsize
  · have hc := card_pointsIn_mul_exp_le (S' := univ) (κE := κ) (C.cells_side_dvd_pi (ℓ.succ_le_k j))
      (Cubes.mem_domains.1 h₁) (mul_nonneg two_pos.le hE₀)
    rw [inter_univ,CubeSystem.pi_side,Scales.cells_side,Nat.mul_div_cancel _ (pow_pos C.L_pos _),
      hm,← neg_mul] at hc
    refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ _ (fun z h ↦ (hz z h).2)).trans ?_)
    rw [nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
      (card_le_card (fun z h ↦ (hz z h).1))) (by positivity)) hc

/-- The indices of the first regular family, grouped by the cell of
the base point as in `TermAction.farPartIn`. -/
abbrev BodyRegularIndex (ℓ : Label C n) :=
  Σ j : Fin n, (Σ _ : (C.pi (j + 1) (ℓ.succ_le_k j)).Idx,
    (Σ _ : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx))

/-- The layer of the domain, which may exceed that of the cell. -/
def bodyRegularLayer (ℓ : Label C n) (i : BodyRegularIndex ℓ) : ℕ :=
  ℓ.layerIndex ((C.pi (i.1 + 1) (ℓ.succ_le_k i.1)).unionSites i.2.2.2) (i.1 + 1)

/-- The cells in the old region up to scale `l`. -/
def oldRegularCells (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (l : ℕ) (i : Fin n) :
    Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx :=
  univ.filter fun b ↦ i.val + 1 ≤ l ∧ (C.pi (i + 1) (ℓ.succ_le_k i)).centre b ∈
    ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X

/-- The far regular domains of a base point in the body, below the cutoff
for large linear size. Here “far” refers to the reach of the cell only. -/
def shortRegularDomains (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (i : Fin n)
    (b : (C.pi (i + 1) (ℓ.succ_le_k i)).Idx) (z : (C.cells (i + 1) (ℓ.succ_le_k i)).Idx) :=
  (ℓ.farDomains (ℓ.succ_le_k i) b z).filter fun Y ↦
    (C.cells (i + 1) (ℓ.succ_le_k i)).centre z ∈ ℓ.innerΛ (i + 1) (ℓ.succ_le_k i) ∧
    Y ∈ ℓ.domainsIn (ℓ.bodyDomain X 0) i ∧
    (C.pi (i + 1) (ℓ.succ_le_k i)).linSize Y ≤
      (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (i + 1)) / 2

/-- The short attached indices of the first regular family. -/
def shortRegular (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (BodyRegularIndex ℓ) :=
  univ.sigma fun i : Fin n ↦ (oldRegularCells ℓ P X (P.oldOrder n) i).sigma fun b ↦
    ((C.cells (i + 1) (ℓ.succ_le_k i)).pointsIn ((C.pi (i + 1) (ℓ.succ_le_k i)).sites b)).sigma
      (shortRegularDomains ℓ P X i b)

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The entire domain of each short regular reading lies in the
comparison region, and its base point belongs to it. -/
theorem short_regular_inside (hX : ℓ.IsSmallOld P X) (hR : 16 ≤ C.R (P.oldOrder n))
    {i : BodyRegularIndex ℓ} (hi : i ∈ shortRegular ℓ P X) :
    let g := C.pi (i.1 + 1) (ℓ.succ_le_k i.1)
    i.2.2.2 ∈ Cubes.domains g.num ∧
    i.2.2.1 ∈ (C.cells (i.1 + 1) (ℓ.succ_le_k i.1)).pointsIn (g.unionSites i.2.2.2) ∧
    g.unionSites i.2.2.2 ⊆ ℓ.thirdInsideSites P X 8 ∧ bodyRegularLayer ℓ i ≤ P.oldOrder n := by
  intro g
  obtain ⟨hb,hrest⟩ := mem_sigma.1 (mem_sigma.1 hi).2
  obtain ⟨hj,hc⟩ := (mem_filter.1 hb).2
  obtain ⟨hz,hY⟩ := mem_sigma.1 hrest
  obtain ⟨hf,_,_,hd⟩ := mem_filter.1 hY
  obtain ⟨hdom,hp,_⟩ := mem_filter.1 (mem_filter.1 hf).1
  have hmem := mem_unionSites.1 (mem_pointsIn.1 hp)
  rw [mem_sites.1 (mem_pointsIn.1 hz)] at hmem
  have hm : g.centre i.2.1 ∈ g.unionSites i.2.2.2 := mem_unionSites.2 (by rwa [cubeOf_centre])
  have hs := inside_of_small_attached hX hj hR (Cubes.mem_domains.1 hdom)
    (not_disjoint_iff.2 ⟨_,hm,hc⟩) hd (le_refl 3)
  have hu := (unionSites_mono (subset_enlargeIter _ _)).trans hs
  exact ⟨hdom,hp,hu,layer_le_of_inside hX hu hj⟩

/-- The bound of the first family in layer `l`, in the units of the
disc estimate. -/
theorem sum_short_regular (hs : ℓ.Separated) (hX : ℓ.IsSmallOld P X)
    (hl : l ≤ P.oldOrder n) {κ : ℝ} (hκ : kappaC + 1 ≤ κ) :
    ∑ i ∈ shortRegular ℓ P X with bodyRegularLayer ℓ i = l,
      Real.exp (-κ * (C.pi (i.1 + 1) (ℓ.succ_le_k i.1)).linSize i.2.2.2) ≤
      ((8 * (C.L : ℝ) ^ 2) ^ 5 * polyExpSup 5 1 * PolymerGrid.D7) *
      ((100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
        (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) * C.M ^ 4 * (1 / (1 - (C.L : ℝ) ^ (-(1 : ℝ))))) := by
  refine le_trans ?_ (sum_regular_layer hs hX hl (oldRegularCells ℓ P X l)
    (fun _ _ hb ↦ (mem_filter.1 hb).2)
    (fun j b z ↦ (shortRegularDomains ℓ P X j b z).filter fun Y ↦ bodyRegularLayer ℓ ⟨j,b,z,Y⟩ = l)
    (fun j b _ z _ Y hY ↦ ⟨(mem_filter.1 (mem_filter.1 hY).1).1,(mem_filter.1 hY).2⟩) hκ)
  rw [shortRegular,filter_sigma,sum_sigma]
  refine sum_le_sum fun i _ ↦ ?_
  rw [filter_sigma,sum_sigma]
  have hsub : oldRegularCells ℓ P X l i ⊆ oldRegularCells ℓ P X (P.oldOrder n) i :=
    fun b hb ↦ mem_filter.2 ⟨mem_univ _,(mem_filter.1 hb).2.1.trans hl,(mem_filter.1 hb).2.2⟩
  rw [← sum_subset hsub]
  · refine sum_le_sum fun b _ ↦ ?_
    rw [filter_sigma,sum_sigma]
  · intro b hb hbl
    apply sum_eq_zero
    intro p hp
    have he := (mem_filter.1 hp).2
    have hi : i.val + 1 ≤ l := he ▸ le_max_right _ _
    exact (hbl (mem_filter.2 ⟨mem_univ _,hi,(mem_filter.1 hb).2.2⟩)).elim

/-- Change of all short attached readings of the first family on the
discs of (5). The subtracted value at the trivial configuration is
constant, so only membership of the current pair is required. -/
theorem forSmall_body_regular (D : ThresholdData) {L : ℕ} (hL : 16 ≤ L) (M : ℕ)
    {E₀ ε : ℝ} (hE₀ : 0 ≤ E₀) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → C.M = M →
    ∀ {N : ℕ} {G : GaugeGroup N} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.Separated → ℓ.IsSmallOld P X →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      ∀ (a : ℂ) (hG : G.LieInput) (κ : ℝ), kappaC + 1 ≤ κ →
      ∀ (A : ∀ j : Fin n, PairSets N (C.pi (j + 1) (ℓ.succ_le_k j)))
        (Dc : DensityCouplings N C),
      (∀ j : Fin n, j.val + 1 ≤ P.oldOrder n →
        (Dc.E (j + 1) (ℓ.succ_le_k j)).IsRegular G (A j) E₀ κ) →
      let S := shortRegular ℓ P X
      let Z := fun i ↦ logInv (s.ĝ n) ^ (7 * D.r) * (C.L : ℝ) ^ (8 * (P.oldOrder n - bodyRegularLayer ℓ i))
      ∀ U : BodyRegularIndex ℓ → ℂ → Config N C.size,
      (∀ i ∈ S, (∀ μ x, AnalyticOnNhd ℂ
        (fun z ↦ (U i z μ x : Matrix (Fin N) (Fin N) ℂ)) (Metric.ball 0 (Z i))) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) (Z i), (∀ μ x, U i z μ x ∈ G.complexified) ∧
          PairOn.ofCurrent a hG _ (U i z) ∈ A i.1 i.2.2.2) →
      let v := fun (i : BodyRegularIndex ℓ) z ↦
        Dc.E (i.1 + 1) (ℓ.succ_le_k i.1) i.2.2.2 (PairOn.ofCurrent a hG _ (U i z)) i.2.2.1
      ‖(∑ i ∈ S, v i 1) - ∑ i ∈ S, v i 0‖ ≤ ε := by
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hpos := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL₁ (neg_lt_zero.2 one_pos))
  have h₇ := PolymerGrid.D7_pos
  have hp := zero_le_one.trans (one_le_polyExpSup 5 one_pos)
  let K := 2 * E₀ * ((8 * (L : ℝ) ^ 2) ^ 5 * polyExpSup 5 1 * PolymerGrid.D7) *
    100 ^ 4 * (M : ℝ) ^ 4 * (1 / (1 - (L : ℝ) ^ (-(1 : ℝ))))
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨γ₁,h₁,h₁',H⟩ := forSmall_old_layers D (show 1 < L by omega) hK hε
  obtain ⟨γ₂,h₂,_,H'⟩ := exists_gamma_of_eventually (Filter.eventually_gt_atTop (1 : ℝ))
  refine ⟨min γ₁ γ₂,lt_min h₁ h₂,(min_le_left _ _).trans_lt h₁',?_⟩
  intro γ hγ hsmall s C hs hCL hm N G n ℓ P X hsep hX N₀ hd a hG κ hκ A Dc hE S Z U hU v
  have hlog := H' γ hγ (hsmall.trans (min_le_right _ _))
  have hR : 16 ≤ C.R (P.oldOrder n) := (show 16 ≤ C.L by omega).trans
    (hs.L_le_R hlog (hX.oldOrder_lt.le.trans ℓ.ord_le))
  let B := fun i : BodyRegularIndex ℓ ↦ 2 * E₀ *
    Real.exp (-κ * (C.pi (i.1 + 1) (ℓ.succ_le_k i.1)).linSize i.2.2.2)
  have hsum := H γ hγ (hsmall.trans (min_le_left _ _)) hs hCL n ℓ.ord_le N₀ P.depth hd
    S (bodyRegularLayer ℓ) v B
  rw [← hCL] at hsum
  have hj (i : BodyRegularIndex ℓ) (hi : i ∈ S) : i.1.val + 1 ≤ P.oldOrder n :=
    (mem_filter.1 (mem_sigma.1 (mem_sigma.1 hi).2).1).2.1
  refine hsum (fun _ hi ↦ (short_regular_inside hX hR hi).2.2.2) ?_ ?_ ?_
  · intro l hl
    unfold B
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_short_regular hsep hX hl hκ)
      (mul_nonneg two_pos.le hE₀)).trans ?_
    have hL' : (1 : ℝ) ≤ C.L := hCL.symm ▸ hL₁.le
    have hprod : (1 : ℝ) ≤ C.L * (C.R (n - P.depth + 1) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hL' (Nat.one_le_cast.2 (pow_pos C.L_pos _))
    calc
      _ = K * (C.L * C.R (n - P.depth + 1) : ℝ) ^ 4 *
          (C.L : ℝ) ^ (4 * (n - P.depth - l)) := by
        unfold K OperationParams.oldOrder
        rw [← hCL,← hm]
        ring
      _ ≤ _ := by gcongr <;> omega
  · intro i hi
    obtain ⟨hd,hp,_,_⟩ := short_regular_inside hX hR hi
    refine ((hE _ (hj i hi)).holomorphicNear _ hd _ hp).holomorphicOn.analyticOnNhd_comp
      (ψ := fun z ↦ PairOn.ofCurrent a hG _ (U i z)) Metric.isOpen_ball ?_ ?_
    · exact fun z hz ↦ (PairOn.analyticAt_toAmbient_ofCurrent a hG _ (U := U i)
        (fun μ x ↦ (hU i hi).1 μ x z hz)).differentiableAt.differentiableWithinAt
    · exact fun z hz ↦ ⟨((hU i hi).2 z hz).2,PairOn.memComplexified_ofCurrent a hG
        ((hU i hi).2 z hz).1⟩
  · intro i hi z hz
    obtain ⟨hd,hp,_,_⟩ := short_regular_inside hX hR hi
    have hx : 0 < logInv (s.ĝ n) := one_pos.trans (hlog.trans_le (hs.logInv_ge ℓ.ord_le))
    have hL' := C.L_pos
    have h0 : (0 : ℂ) ∈ Metric.ball 0 (Z i) := Metric.mem_ball_self (by unfold Z; positivity)
    have hv := (hE _ (hj i hi)).norm_le _ hd _ hp
    unfold B
    rw [mul_assoc,two_mul]
    exact (norm_sub_le ..).trans
      (add_le_add (hv _ ((hU i hi).2 z hz).2) (hv _ ((hU i hi).2 0 h0).2))

end LumpedOscillation

end CoreLean.WilsonLoop

end
