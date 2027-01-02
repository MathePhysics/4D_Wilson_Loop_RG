module

public import CoreLean.WilsonLoop.Core.LocalCubeMargin
public import CoreLean.WilsonLoop.Core.ScalarGalerkin
import CoreLean.LocalUnitsCubeGeom
import CoreLean.RAF2
import CoreLean.RegularOn
import CoreLean.WilsonLoop.Core.BondLiftLocality
import CoreLean.WilsonLoop.Core.LocalScalarUnits
import CoreLean.WilsonLoop.Core.SmallOnTransports

/-!
# The scalar operators of two runs on a local cube

## Main statements

* `Lattices.SeqDom.preimage_closedBall_ne_univ`: a ball of radius below a quarter of the torus does
  not contain all fine sites.
* `preimage_cubeSpec_tgt_ne_univ`: the Dirichlet domains of local cubes are proper.
* `exists_unitG'_of_smallOn`: the scalar operator is invertible on a proper domain if the field is
  small near the domain and near the first domain of the sequence.
* `cubeShift_regB_subset`, `cubeShift_regB_subset_tcube`: the blocks over run A's Dirichlet domain
  lie in the domain of run B and in its region of smallness.
* `exists_isUnit_scalar_of_onLocalCubes`: the scalar operators of both runs are invertible.
* `exists_trans_mem_of_onLocalCubes`: the one-step transports over the blocks of run A's Dirichlet
  domain have values in the gauge group.
* `exists_scalarGalerkinEstimates_of_onLocalCubes`: on local cubes, the two propagator estimates
  imply all hypotheses of the scalar Galerkin estimate.

## Implementation notes

The fields are controlled only on the cube enlarged by `b + 9` layers. Invertibility therefore uses
the links and transports near the Dirichlet domains, and the lift uses only the one-step
transports over the blocks of run A's domain.

## References

Core `def:walk-cubes`, `thm:propagators`(i), Supplement `def:two-local-sequences`,
`prop:data-operators`(i).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages MultiscaleAverages SequenceOperators WalkLocal SFBounds
  SmallFieldBlocks SmallFieldDecay RetainedUnit RetainedGauge BlockHolonomies WilsonLoop

/-- Two fine sites have the distance `L^{m_𝕋}`, half the period of the torus. Hence a ball of
smaller diameter does not contain all sites (Core `def:lattices`). -/
theorem Lattices.SeqDom.preimage_closedBall_ne_univ (S : SeqDom) (c : Tor (ellT S.L S.mT)) {r : ℝ}
    (hr : 2 * r < (S.L : ℝ) ^ S.mT) : S.ef ⁻¹' Metric.closedBall c r ≠ Set.univ := by
  intro h
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  let a : Site (SequenceAverages.N0 S) := fun _ ↦ ((S.L ^ (S.mT + S.k) : ℕ) : ZMod _)
  have hlt : S.L ^ (S.mT + S.k) < SequenceAverages.N0 S := by
    have := pow_pos S.Lpos (S.mT + S.k)
    rw [SequenceAverages.N0_eq]
    omega
  have hdist : (S.L : ℝ) ^ S.mT ≤ dist (S.ef a) (S.ef 0) := by
    refine le_trans (le_of_eq ?_) (dist_le_pi_dist (S.ef a) (S.ef 0) 0)
    have ha : S.ef a 0 = ((ellT S.L S.mT / 2 : ℝ) : AddCircle (ellT S.L S.mT)) := by
      change ((((a 0).val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) = _
      rw [show (a 0).val = S.L ^ (S.mT + S.k) from ZMod.val_cast_of_lt hlt, eta, ellT, pow_add]
      congr 1
      push_cast
      field_simp
    have h0 : S.ef 0 0 = 0 := by
      change ((((0 : ZMod (SequenceAverages.N0 S)).val : ℝ) * eta S.L S.k : ℝ) :
        AddCircle (ellT S.L S.mT)) = _
      simp
    rw [ha, h0, dist_zero_right, AddCircle.norm_half_period_eq, ellT, abs_of_pos (by positivity)]
    ring
  have hm (x) : dist (S.ef x) c ≤ r := by
    have hx : x ∈ S.ef ⁻¹' Metric.closedBall c r := h ▸ Set.mem_univ x
    exact hx
  linarith [dist_triangle_right (S.ef a) (S.ef 0) c, hm a, hm 0]

/-- The Dirichlet ball of a local sequence with an enlargement `b ≤ 4` does not contain all fine
sites of a torus of side at least `28 M` (Core `def:walk-cubes`(ii)). -/
theorem WalkLocal.preimage_cubeSpec_tgt_ne_univ (S : SeqDom) {e m b : ℕ} (hme : m + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT)) (hb : b ≤ 4)
    (hT : 28 * S.L ^ S.mM ≤ S.L ^ S.mT) :
    S.ef ⁻¹' (cubeSpec S e m b hme heM j hj c).tgt 0 ≠ Set.univ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hpow : 0 < (S.L : ℝ) ^ S.mM := by positivity
  have hsp : sp S.L S.k j ≤ 1 := by
    rw [sp, eta, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hL hj
  have hside : sM S j ≤ (S.L : ℝ) ^ S.mM := by
    rw [sM, Nat.cast_pow]
    exact mul_le_of_le_one_right hpow.le hsp
  have hT : 28 * (S.L : ℝ) ^ S.mM ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast hT
  have hb : (b : ℝ) ≤ 4 := by exact_mod_cast hb
  have hρ := cubeSpec_ρ_zero_le S hme heM hj c (b := b)
  rw [LocalSpec.tgt_zero_eq_closedBall]
  refine S.preimage_closedBall_ne_univ c ?_
  nlinarith [sM_pos (S := S) j]

/-- A lattice step from a site in the Dirichlet ball stays in the ninth further enlargement of the
cube (Core `def:walk-cubes`(ii), Supplement `def:two-local-sequences`(iii)). -/
private theorem mem_tcube_of_dist_le_a0 (S : SeqDom) {e m b : ℕ} (hme : m + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))
    {x z : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ (cubeSpec S e m b hme heM j hj c).tgt 0) (hz : dist (S.ef z) (S.ef x) ≤ a0 S) :
    z ∈ tcube S j c (b + 9) := by
  have h₁ : a0 S ≤ sp S.L S.k j := by
    simpa only [sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le j)
  have h₂ : a0 S ≤ sM S j := h₁.trans (le_mul_of_one_le_left (Lattices.sp_pos S.Lpos j).le
    (by exact_mod_cast Nat.one_le_pow _ _ S.Lpos))
  exact tcube_mono S j c (by omega) (mem_tcube_of_dist_le S hme heM hj c x z hx (hz.trans h₂))

/-- Core `thm:propagators`(i) for the scalar operator at a field which is small near a Dirichlet
domain `D` other than the torus and within two spacings of the largest layer `j + 1` around the
first domain of the sequence. Nothing is assumed about the field elsewhere. The threshold depends
on `N` and `L = 2h + 1` only. -/
theorem exists_unitG'_of_smallOn (N h : ℕ) [NeZero N] (hh : 1 ≤ h) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ S : SeqDom, hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ (G : GaugeGroup N) (hG : G.LieInput) j Q U (α : ℝ), 0 ≤ α → α ≤ α₀ →
      SmallOn G S j Q U α 0 → ∀ D : Set (Site (SequenceAverages.N0 S)), D ≠ Set.univ →
      (∀ x ∈ D, ∀ z, dist (S.ef z) (S.ef x) ≤ a0 S → z ∈ Q) →
      (∀ x, S.toDomSeq.sc x ≤ j + 1) →
      (∀ w ∈ S.Ω 1, ∀ z, dist (S.ef z) w ≤ 2 * sp S.L S.k (j + 1) → z ∈ Q) →
      IsUnit (CompressedInverse.ckern (piF0 hG D)
        (DeltaP S (fun _ ↦ True) (fun W ↦ LogM W.val) U 1)) := by
  obtain ⟨α₀, hα₀, hW⟩ := exists_Wf_mem_unitary_of_smallOn N h hh
  refine ⟨α₀, hα₀, ?_⟩
  intro S he hn G hG j Q U α hα hαc hs D hD hDQ hj hQ
  refine BlockFormDirichlet.unitG'_of_unitary_near S hG hD (fun μ x hx ↦ ?_)
    fun y hy x _ _ ↦ hW S he hn G j Q U α hα hαc hs y hy (hj y) (fun hp z hz ↦ ?_) x
  · have ha := (a0_pos S).le
    refine G.unitary _ (hs.mem_carrier ?_ ?_)
    · rcases hx with hx | hx
      · exact hDQ x hx x ((dist_self _).trans_le ha)
      · exact hDQ _ hx x ((dist_comm _ _).trans_le (RetainedSmallField.dist_ef_add_unit S x μ))
    · rcases hx with hx | hx
      · exact hDQ x hx _ (RetainedSmallField.dist_ef_add_unit S x μ)
      · exact hDQ _ hx _ ((dist_self _).trans_le ha)
  · refine hQ _ (S.Ω_anti hp (detB_facts S hy).2.2.2.1) z (hz.trans ?_)
    exact mul_le_mul_of_nonneg_left (S.sp_mono (hj y)) zero_le_two

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (b : ℕ) {e m : ℕ}
  (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k)
  (c : Tor (ellT S.L S.mT)) (hj₀ : 0 < j)

local notation "B" => s.cubeShift b hme heM hj c hj₀
local notation "LA" => cubeSpec S e m b hme heM j hj c
local notation "LB" => cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c

/-- A point of a block over run A's Dirichlet domain lies within half a spacing of `T^{(0)}` of
the first domain of run B (Supplement `def:two-local-sequences`(ii)). -/
private theorem exists_mem_E_dist_le_of_regB {y : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hy : y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ (B).dir)
    {z : Site (SequenceAverages.N0 s.fine)} (hz : z ∈ RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S)) :
    ∃ w ∈ (B).E, dist (s.fine.ef z) w ≤ sp S.L (S.k + 1) 1 / 2 :=
  ⟨_, ((B).mem_cast_dir_iff y).1 hy,
    blockN_subset_blockN_of_mem_regB (B).fine (l := 0) (Nat.succ_pos _) (y := y) hz
      (mem_blockN_zero _)⟩

/-- The blocks over run A's Dirichlet domain lie in the region of smallness of run B
(Supplement `def:two-local-sequences`(iii)). -/
theorem cubeShift_regB_subset_tcube {y : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hy : y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ (B).dir) :
    RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ tcube s.fine (j + 1) c (b + 9) := by
  intro z hz
  obtain ⟨w, hw, hd⟩ := s.exists_mem_E_dist_le_of_regB b hme heM hj c hj₀ hy hz
  have h₁ := Lattices.sp_pos (k := S.k + 1) S.Lpos 1
  have h₂ : sp S.L (S.k + 1) 1 ≤ sp S.L (S.k + 1) (j + 2) := s.fine.sp_mono (by omega)
  have h₃ : sp S.L (S.k + 1) 1 / 2 ≤ 10 * sp S.L (S.k + 1) (j + 2) := by linarith
  exact s.cubeShift_margin b hme heM hj c hj₀ w hw z (hd.trans h₃)

/-- The blocks over run A's Dirichlet domain lie in that of run B, which is wider by more than a
block (Supplement `prop:data-operators`(i), the lift argument). -/
theorem cubeShift_regB_subset {y : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hy : y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ (B).dir) :
    RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ s.fine.ef ⁻¹' (LB).tgt 0 := by
  intro z hz
  obtain ⟨w, hw, hd⟩ := s.exists_mem_E_dist_le_of_regB b hme heM hj c hj₀ hy hz
  have hE := s.cubeShift_E_subset b hme heM hj c hj₀ hw
  rw [LocalSpec.tgt_zero_eq_closedBall, Metric.mem_closedBall,
    ← s.cubeSpec_ρ_succ b hme heM hj c 0] at hE
  change s.fine.ef z ∈ (LB).tgt 0
  rw [LocalSpec.tgt_zero_eq_closedBall, Metric.mem_closedBall]
  refine (dist_triangle _ _ _).trans ((add_le_add hd hE).trans ?_)
  have h1 := Lattices.sp_pos (k := S.k + 1) S.Lpos 1
  have hρ : (LB).ρ 1 + sp S.L (S.k + 1) 1 ≤ (LB).ρ 0 :=
    cubeSpec_ρ_one_add_le s.fine hme heM (Nat.succ_le_succ hj) c (Nat.succ_pos j)
  linarith

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- Core `thm:propagators`(i) for the scalar operators of both runs on the local cubes of Supplement
`prop:data-operators`(i), with the enlargements `b ≤ 4` of Core `def:walk-cubes`(ii). -/
theorem exists_isUnit_scalar_of_onLocalCubes (hG : G.LieInput) (L : ℕ) (hL : 28 ≤ L) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m₀ e₀ d₀ : ℕ) (δ₀ : ℝ),
      OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun {T} b t U D ↦ b ≤ 4 →
        IsUnit (CompressedInverse.ckern (piF0 hG t.dir) (DeltaP T (fun _ ↦ True)
          (fun W ↦ LogM W.val) (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) 1)) ∧
        IsUnit (CompressedInverse.ckern (piF0 hG D)
          (DeltaP t.fine (fun _ ↦ True) (fun W ↦ LogM W.val) U 1)) := by
  obtain ⟨α, hα, hunit⟩ := exists_unitG'_of_smallOn N (max 1 ((L - 1) / 2)) (le_max_left ..)
  refine ⟨α, hα, ?_⟩
  intro m₀ e₀ d₀ δ₀ S hSL s e m b hme heM j hj hj₀ c U _ _ _ hT _ _ hsU hsV hb
  have hh : hS S = max 1 ((L - 1) / 2) := by
    rw [← hSL]
    exact (max_eq_right (one_le_hS S S.three_le_L)).symm
  have hT : 28 * S.L ^ S.mM ≤ S.L ^ S.mT := by
    have hlt : S.mM < S.mT := by
      by_contra! hle
      have h₁ := Nat.pow_le_pow_right S.Lpos hle
      rw [← hSL] at hT
      omega
    exact (Nat.mul_le_mul_right _ (hL.trans_eq hSL.symm)).trans
      ((pow_succ' S.L S.mM).symm.trans_le (Nat.pow_le_pow_right S.Lpos hlt))
  let t := s.cubeShift b hme heM hj c hj₀
  let A := cubeSpec S e m b hme heM j hj c
  have hdir : t.dir ⊆ S.ef ⁻¹' A.tgt 0 :=
    Set.preimage_mono (s.cubeShift_E_subset b hme heM hj c hj₀)
  have hneA : t.dir ≠ Set.univ := fun hu ↦ preimage_cubeSpec_tgt_ne_univ S hme heM hj c hb hT
    (Set.univ_subset_iff.1 (hu.symm.subset.trans hdir))
  constructor
  · exact hunit A.toSeqDom hh (hn_of_mM S (by omega)) G hG j _ _ _ hα.le le_rfl hsV t.dir hneA
      (fun x hx z hz ↦ mem_tcube_of_dist_le_a0 S hme heM hj c (hdir hx) hz) A.sc_le_succ
      fun w hw z hz ↦ s.cubeShift_margin_coarse b hme heM hj c hj₀ w (t.sub hw) z
        (hz.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos _).le))
  · exact hunit t.fine hh (hn_of_mM s.fine (by change 2 ≤ S.mM; omega)) G hG (j + 1) _ _ _ hα.le
      le_rfl hsU _ (preimage_cubeSpec_tgt_ne_univ s.fine hme heM (Nat.succ_le_succ hj) c hb hT)
      (fun x hx z hz ↦ mem_tcube_of_dist_le_a0 s.fine hme heM (Nat.succ_le_succ hj) c hx hz)
      (s.cubeShift_sc_le b hme heM hj c hj₀) fun w hw z hz ↦
        s.cubeShift_margin b hme heM hj c hj₀ w hw z
          (hz.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos _).le))

/-- The one-step transports over the blocks of run A's Dirichlet domain have values in `G` on the
local cubes of Supplement `prop:data-operators`(i) (Core `prop:relative-average`). -/
theorem exists_trans_mem_of_onLocalCubes [CompactSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m₀ e₀ d₀ : ℕ) (δ₀ : ℝ),
      OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun {T} _ t U _ ↦
        ∀ y : Site (nn (hS T) T.mT (T.k + 1) 1), y.cast (nn_succ_succ (hS T) T.mT T.k 0) ∈ t.dir →
          ∀ p, RelativeAverage.trans U (up (hS T) T.mT (T.k + 1) 0 y) (hS T) p ∈ G.carrier := by
  obtain ⟨α, hα, htrans⟩ := exists_trans_mem_of_smallOn hG (max 1 ((L - 1) / 2))
  refine ⟨α, hα, ?_⟩
  intro m₀ e₀ d₀ δ₀ S hSL s e m b hme heM j hj hj₀ c U _ _ _ _ _ _ hsU _ y hy
  have hh : max 1 ((L - 1) / 2) = hS S := by
    rw [← hSL]
    exact max_eq_right (one_le_hS S S.three_le_L)
  rw [hh] at htrans
  have hn := hn_of_mM s.fine (by change 2 ≤ S.mM; omega) 0
  exact htrans s.fine ((Nat.add_le_add_left (by norm_num) _).trans hn) _ _ U _ hα.le le_rfl hsU _
    (s.cubeShift_regB_subset_tcube b hme heM hj c hj₀ hy)

/-- On the local cubes of Supplement `prop:data-operators`(i) with the enlargements `b ≤ 4` of Core
`def:walk-cubes`(ii), the two estimates of the one-run scalar propagators imply the remaining
hypotheses of the scalar Galerkin estimate: invertibility in both runs (Core `thm:propagators`(i))
and the mapping properties of the cut average and the lift. The smallness threshold is uniform in
the sequences, the cube, the field and the constants of the two estimates. -/
theorem exists_scalarGalerkinEstimates_of_onLocalCubes [CompactSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) (hL : 28 ≤ L) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m₀ e₀ d₀ : ℕ) (δ₀ : ℝ),
      OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 → ∀ β δ K : ℝ,
        t.HasScalarPropagatorBounds hG U D β δ K → t.HasScalarGalerkinEstimates hG U D β δ K := by
  obtain ⟨α₁, hα₁, hunit⟩ := exists_isUnit_scalar_of_onLocalCubes hG L hL
  obtain ⟨α₂, hα₂, htrans⟩ := exists_trans_mem_of_onLocalCubes hG L
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, ?_⟩
  intro m₀ e₀ d₀ δ₀ S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb β δ K hK
  have hu := (hunit m₀ e₀ d₀ δ₀).mono le_rfl le_rfl le_rfl (min_le_left _ α₂) S hSL s e m b hme heM
    j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  have ht := (htrans m₀ e₀ d₀ δ₀).mono le_rfl le_rfl le_rfl (min_le_right α₁ _) S hSL s e m b hme
    heM j hj hj₀ c U hm he hd hT hw hl hsU hsV
  have hlift (X) := SeqDom.IsLocalShift.support_firstLift_subset (hG := hG) (U := U)
    (s := s.cubeShift b hme heM hj c hj₀)
    (fun _ hy ↦ s.cubeShift_regB_subset b hme heM hj c hj₀ hy) X
  exact
    { toHasScalarPropagatorBounds := hK
      unitA := hu.1
      unitB := hu.2
      average := fun _ ↦ SeqDom.IsLocalShift.piF0_restrictQp_of_trans_mem ht
      lift := fun X ↦ SeqDom.IsLocalShift.piF0_firstLift_of_trans_mem ht (hlift X) }

end WilsonLoop

end CoreLean
