module

public import CoreLean.BlockFormDirichletScalarKernel
public import CoreLean.BlockFormDirichletScalarUnits
public import CoreLean.RetainedBaseFieldBounds
public import CoreLean.RetainedLandauOperatorsMovedPlaquettes
public import CoreLean.WilsonLoop.Core.CompressedInverseCoercive
public import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Projection
public import CoreLean.WilsonLoop.Lattice.SitePeriodic

/-!
# The projection `R` of two nested Dirichlet domains, without regularity beyond the domain

The Landau gauge condition `R D^* A = 0` of `def:landau-operators` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) is formed with the projection `R` of a Dirichlet domain.
`lem:nested-dirichlet` says that `R` is the same for two nested domains, and
`lem:support-moved-minimiser` uses this for a support `W` and its inner domain `W°`.

Upstream proves it (`CoreLean.WalkLocal.retained_nested_scalar_remainder`) where all the operators
of both domains are invertible, and obtains the inverses from walk expansions, which need the
configuration to be regular on a neighbourhood of the domain.  On a support `W` a configuration is
given on the bonds of `W` only.  For `R` less is needed, and it holds there:

* `Δ' = D^*D + Q'^*𝖺Q'` on the functions which vanish off a domain other than the torus is
  invertible at every gauge field with unitary averaging transports.  Its form is the sum of
  `‖D f‖²` and the squares of the averages; if it vanishes, `|f|` is constant, so `f = 0`.
* `Q'G'^2Q'^*` is then invertible (upstream's `block_dirichlet_unit_of_scalar`).

## Main statements

* `CoreLean.BlockFormDirichlet.unitG'_of_ne_univ`: `Δ'` is invertible on a domain which is not the
  torus.
* `CoreLean.BlockFormDirichlet.RsD_eq_of_subset`: `R` is the same for two nested domains on which
  `Δ'` and `Q'G'^2Q'^*` are invertible.
* `CoreLean.BlockFormDirichlet.RsD_eq_of_subset_of_ne_univ`: `R` is the same for two nested domains,
  neither of which is the torus, at a gauge field with unitary averaging transports in `G^c`.
* `CoreLean.BlockFormDirichlet.exists_RsD_eq_of_fieldBounds`: `R` is the same for two nested domains
  at every gauge field which is regular with a small constant on the larger one, unless only the
  larger one is the torus.

## References

* Core, `def:landau-operators`, `lem:nested-dirichlet`, `lem:support-moved-minimiser`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open SequenceAverages SequenceOperators

/-! ### The kernel of the covariant gradient -/

section Gradient

variable {N n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **A function with covariant gradient `0` which vanishes at one point is `0`**: its norm is
constant on the torus, since the transports of a gauge field preserve the norm. -/
theorem eq_zero_of_D0L_eq_zero {a : ℂ} (ha : a ≠ 0) {U : Config N n} (hU : U.IsGaugeField)
    {f : Form0 N n} (h : D0L a U f = 0) {x₀ : Site n} (h₀ : f x₀ = 0) : f = 0 := by
  have hper (μ : Fin 4) : Function.Periodic (fun x ↦ ‖f x‖) (unit n μ) := fun x ↦ by
    have e : a⁻¹ • (Ad (U μ x) (f (x + unit n μ)) - f x) = 0 := congrFun (congrFun h μ) x
    rw [smul_eq_zero, or_iff_right (inv_ne_zero ha), sub_eq_zero] at e
    change ‖f (x + unit n μ)‖ = ‖f x‖
    rw [← e]
    exact (SupportCont.opNorm_Ad_unitary (hU μ x) _).symm
  funext x
  have := periodic_of_periodic_unit hper (x - x₀) x₀
  simpa [h₀] using this

end Gradient

namespace BlockFormDirichlet

open Lattices SeqDom SequenceSymmetry SFBounds CompressedInverse PairConcrete SmallFieldBlocks
  SmallFieldDecay SequenceIndex ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

/-! ### The form of `Δ'` -/

/-- **The form of `Δ'` vanishes only at covariantly constant functions** at a gauge field with
unitary averaging transports: the form of `Δ' = D^*D + Q'^*𝖺Q'` is `‖D f‖²` plus a sum of
squares. -/
theorem D0L_eq_zero_of_pairForm0_star_DeltaP (S : SeqDom) {U : Config N (SequenceAverages.N0 S)}
    (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {f : Form0 N (SequenceAverages.N0 S)}
    (h : pairForm0 (aC S) (star f) (DeltaP S (fun _ ↦ True) logM U 1 f) = 0) :
    D0L (aC S) U f = 0 := by
  have hstar := Qpseq_commutes_of_unitary_transports S
    (⟨fun _ ↦ True, logM, U, 0, 1, Set.univ⟩ : Data S N) rfl rfl hW f
  have hPhi : Phi S.toDomSeq U (Wf S U) f (cstar f) = 0 := by
    have e := (pairForm0_DeltaP S U f (cstar f)).symm.trans ((pairForm0_symm _ _ _).trans h)
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero 2 (aC_ne S))
  have hhs (Z : Mat) : (ntr (Z * Z.conjTranspose)).re = hs2 Z := by rw [ntr_mul_comm, hs2]
  have havg (y) (hy : y ∈ detB S.toDomSeq) : avgW S.toDomSeq (Wf S U) y (cstar f) =
      (avgW S.toDomSeq (Wf S U) y f).conjTranspose := by
    rw [← Qpseq_toBP S U _ hy, ← Qpseq_toBP S U _ hy]
    exact congrFun hstar _
  have hre := congrArg Complex.re hPhi
  rw [Phi, Complex.add_re, Complex.zero_re] at hre
  simp only [Complex.re_sum, DU_cstar U hU, hhs] at hre
  have h₁ : 0 ≤ ∑ y ∈ detB S.toDomSeq, (((aseq 1 S.toDomSeq.L (S.toDomSeq.sc y) *
      (S.toDomSeq.L : ℝ) ^ (2 * S.toDomSeq.sc y) : ℝ) : ℂ) *
        ntr (avgW S.toDomSeq (Wf S U) y f * avgW S.toDomSeq (Wf S U) y (cstar f))).re := by
    refine Finset.sum_nonneg fun y hy ↦ ?_
    rw [havg y hy, Complex.re_ofReal_mul, hhs]
    exact mul_nonneg (mul_nonneg (aseq_pos one_pos _ _).le (by positivity)) (hs2_nonneg _)
  have h₂ (x) : 0 ≤ ∑ μ : Fin 4, hs2 (DU U f μ x) := Finset.sum_nonneg fun _ _ ↦ hs2_nonneg _
  have h₃ : ∑ x, ∑ μ : Fin 4, hs2 (DU U f μ x) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun x _ ↦ h₂ x)
  funext μ x
  have h₄ := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ h₂ x).1 h₃ x (Finset.mem_univ x)
  have h₅ := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ hs2_nonneg _).1 h₄ μ (Finset.mem_univ μ)
  rw [D0L_eq S, eq_zero_of_hs (by simp [hs, h₅] : hs (DU U f μ x) = 0), smul_zero]
  rfl

/-- **`Δ'` is invertible on a domain which is not the torus**, at every gauge field with unitary
averaging transports (Core, `def:landau-operators`): a function in the kernel vanishes off the
domain and has constant norm.  On the torus the constants have to be excluded with the averages, and
upstream uses the regularity of the configuration. -/
theorem unitG'_of_ne_univ (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    {U : Config N (SequenceAverages.N0 S)} {D : Set (Site (SequenceAverages.N0 S))}
    (hD : D ≠ Set.univ) (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM U 1)) := by
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem D).1 hD
  refine isUnit_ckern_of_star (pairForm0 (aC S)) (piF0_idem hG D) (piF0_symm hG D _)
    (piF0_star hG D) fun f hf h ↦ ?_
  have h₀ : f x₀ = 0 := by
    rw [← hf]
    exact Set.indicator_of_notMem hx₀ fun y ↦ piProj hG (f y)
  exact eq_zero_of_D0L_eq_zero (aC_ne S) hU (D0L_eq_zero_of_pairForm0_star_DeltaP S hU hW h) h₀

/-! ### The projection `R` of nested domains -/

omit [NeZero N] in
/-- A function which vanishes off a domain has the same compression to every larger domain. -/
theorem piF0_eq_of_subset {n : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {D D' : Set (Site n)}
    (hD : D ⊆ D') {f : Form0 N n} (hf : ∀ x ∉ D, f x = 0) : piF0 hG D f = piF0 hG D' f := by
  funext x
  change D.indicator (fun y ↦ piProj hG (f y)) x = D'.indicator (fun y ↦ piProj hG (f y)) x
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hD hx)]
  · have h₀ : piProj hG (f x) = 0 := by
      rw [hf x hx, RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem]
    rw [Set.indicator_of_notMem hx]
    by_cases hx' : x ∈ D'
    · rw [Set.indicator_of_mem hx', h₀]
    · rw [Set.indicator_of_notMem hx']

/-- **`R` is the same for two nested domains** (Core, `lem:nested-dirichlet`): it is enough that
`Δ'` and `Q'G'^2Q'^*` are invertible on both domains, that the averages keep the functions with
values in `𝔤^c`, and that the smaller domain contains the points at the distance at most `2a₁` from
`Ω₁`.  Upstream's `CoreLean.WalkLocal.retained_nested_scalar_remainder` is this statement with the
inverses of all operators of the two domains as hypotheses.  Both sides are self-adjoint
projections, with range `Δ'` of the kernel of `Q'`; a function in the kernel of `Q'` vanishes at the
determining points of the scale `a₀`, hence, with its image under `Δ'`, off the smaller domain. -/
theorem RsD_eq_of_subset (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    {U : Config N (SequenceAverages.N0 S)} {Ω Ω' : Set (Tor (ellT S.L S.mT))} (hΩ : Ω ⊆ Ω')
    (hΩ₁ : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ Ω)
    (hK : UnitG' S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω⟩ : Data S N))
    (hM : UnitMD S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω⟩ : Data S N))
    (hK' : UnitG' S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω'⟩ : Data S N))
    (hM' : UnitMD S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω'⟩ : Data S N))
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified) :
    RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) =
      RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω') := by
  let d (Ω : Set (Tor (ellT S.L S.mT))) : Data S N := ⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω⟩
  have h₁ (x) (hx : S.ef x ∈ S.Ω 1) : S.ef x ∈ Ω :=
    hΩ₁ _ hx _ (by rw [dist_self]; exact mul_nonneg zero_le_two (SeqDom.sp_pos S.Lpos 1).le)
  have hrange (f : Form0 N (SequenceAverages.N0 S)) (hf : Qpseq S (fun _ ↦ True) logM U f = 0) :
      piF0 hG (S.ef ⁻¹' Ω) f = piF0 hG (S.ef ⁻¹' Ω') f ∧
        piF0 hG (S.ef ⁻¹' Ω) (DeltaP S (fun _ ↦ True) logM U 1 f) =
          piF0 hG (S.ef ⁻¹' Ω') (DeltaP S (fun _ ↦ True) logM U 1 f) :=
    have h (x) (hx : x ∉ S.ef ⁻¹' Ω) := scalar_avg_kernel_delta_supported S _ _ U 1 Ω hΩ₁ f hf x hx
    ⟨piF0_eq_of_subset hG (Set.preimage_mono hΩ) fun x hx ↦ (h x hx).1,
      piF0_eq_of_subset hG (Set.preimage_mono hΩ) fun x hx ↦ (h x hx).2⟩
  have hR := scalar_dirichlet_projection_range S hG (d Ω) hK hM
    (scalar_average_retained S hG U _ h₁ hWc)
  have hR' := scalar_dirichlet_projection_range S hG (d Ω') hK' hM'
    (scalar_average_retained S hG U _ (fun x hx ↦ hΩ (h₁ x hx)) hWc)
  refine LinearMap.BilinForm.eq_of_isIdempotentElem_of_range_eq
    (pairForm0_nondegenerate (a0_pos S)).1
    (LinearMap.ext (dirichlet_Rs_idem S hG (d Ω) hM))
    (LinearMap.ext (dirichlet_Rs_idem S hG (d Ω') hM'))
    (RsD_symm S hG (d Ω) hK hM) (RsD_symm S hG (d Ω') hK' hM') ?_
  refine hR.trans (Eq.trans (Set.ext fun w ↦ exists_congr fun f ↦ ?_) hR'.symm)
  refine ⟨fun ⟨hf, hQ, hA⟩ ↦ ?_, fun ⟨hf, hQ, hA⟩ ↦ ?_⟩
  · exact ⟨(hrange f hQ).1.symm.trans hf, hQ, (hrange f hQ).2.symm.trans hA⟩
  · exact ⟨(hrange f hQ).1.trans hf, hQ, (hrange f hQ).2.trans hA⟩

/-- **`R` is the same for two nested domains, neither of which is the torus**, at every gauge field
with unitary averaging transports in `G^c` (Core, `lem:nested-dirichlet`): no regularity of the
configuration beyond the determining blocks is used (`unitG'_of_ne_univ`,
`block_dirichlet_unit_of_scalar`, `RsD_eq_of_subset`). -/
theorem RsD_eq_of_subset_of_ne_univ (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    {U : Config N (SequenceAverages.N0 S)} {Ω Ω' : Set (Tor (ellT S.L S.mT))} (hΩ : Ω ⊆ Ω')
    (hΩ₁ : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ Ω)
    (hne : S.ef ⁻¹' Ω' ≠ Set.univ) (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified) :
    RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) =
      RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω') := by
  have hne₀ : S.ef ⁻¹' Ω ≠ Set.univ := fun h ↦
    hne (Set.univ_subset_iff.1 (h ▸ Set.preimage_mono hΩ))
  have hK := unitG'_of_ne_univ S hG hne₀ hU hW
  have hK' := unitG'_of_ne_univ S hG hne hU hW
  exact RsD_eq_of_subset S hG hΩ hΩ₁ hK (block_dirichlet_unit_of_scalar S hG U _ hU hW hWc hK)
    hK' (block_dirichlet_unit_of_scalar S hG U _ hU hW hWc hK') hWc

/-- A domain which contains a wide domain is wide (Core, `def:dirichlet-domain`(iii)). -/
theorem _root_.CoreLean.Lattices.SeqDom.IsWide.mono {S : SeqDom}
    {Ω Ω' : Set (Tor (ellT S.L S.mT))} (h : S.IsWide Ω) (hΩ : Ω ⊆ Ω') : S.IsWide Ω' := by
  rcases h with rfl | h
  · exact .inl (Set.univ_subset_iff.1 hΩ)
  · exact .inr fun x hx ↦ hΩ (h x hx)

/-- The averaging transports of a gauge field with the bounds `eq:base-setting` on a wide domain have
values in the group. -/
private theorem exists_Wf_mem_of_fieldBounds {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), S.IsWide Ω →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U → ∀ α : ℝ, 0 ≤ α →
        (L : ℝ) ^ 2 * α ≤ c → WalkLocal.RetainedBaseFieldBounds hG (S.ef ⁻¹' Ω) U α →
        ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S U y x ∈ G.carrier := by
  obtain ⟨c, hc, h⟩ := Wf_mem_G_of_scaled_plaquettes_on ((L - 1) / 2) (by omega) G hGc
  refine ⟨c, hc, fun S hSL hm hRM Ω hw U hU α hα hs hb ↦ ?_⟩
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  exact h S (by simp [hS, hSL]) hRM' (hn_of_mM S hm) U hU α hα
    (by rw [hSL, mul_comm]; exact hs) (S.ef ⁻¹' Ω)
    (fun y _ hy z hz ↦ WalkLocal.positive_average_region_retained
      (WalkLocal.retained_landau_wide_domain_conditions Ω hw).1 hRM' hy (S.toDomSeq.mem_sc y)
      z hz)
    fun j hj ↦ Set.inter_comm _ _ ▸ (hb j hj).1

/-- **The projection `R` of two nested domains with invertible operators** (Core,
`lem:nested-dirichlet`): for wide domains `Ω ⊆ Ω'` on which `Δ'` and `Q'G'^2Q'^*` are invertible, and
a gauge field with the bounds `eq:base-setting` on `Ω'` with a small constant.  This is the case
where `Ω'` is the torus, which `exists_RsD_eq_of_fieldBounds` excludes. -/
theorem exists_RsD_eq_of_fieldBounds_of_units {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ Ω Ω' : Set (Tor (ellT S.L S.mT)), Ω ⊆ Ω' → S.IsWide Ω →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U → ∀ α : ℝ, 0 ≤ α →
        (L : ℝ) ^ 2 * α ≤ c → WalkLocal.RetainedBaseFieldBounds hG (S.ef ⁻¹' Ω') U α →
        UnitG' S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω⟩ : Data S N) →
        UnitMD S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω⟩ : Data S N) →
        UnitG' S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω'⟩ : Data S N) →
        UnitMD S hG (⟨fun _ ↦ True, logM, U, 0, 1, S.ef ⁻¹' Ω'⟩ : Data S N) →
        RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) =
          RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω') := by
  obtain ⟨c, hc, h⟩ := exists_Wf_mem_of_fieldBounds (N := N) hG hGc hL
  exact ⟨c, hc, fun S hSL hm hRM Ω Ω' hΩ hw U hU α hα hs hb hK hM hK' hM' ↦
    RsD_eq_of_subset S hG hΩ (WalkLocal.retained_nested_wide_margin Ω hw) hK hM hK' hM'
      fun y hy x _ ↦ AverageHolo.carrier_le_complexified G hGc hconn
        (h S hSL hm hRM Ω' (hw.mono hΩ) U hU α hα hs hb y hy x)⟩

/-- **The projection `R` of two nested domains at a field regular on the larger one** (Core,
`lem:nested-dirichlet`): for wide domains `Ω ⊆ Ω'` and a gauge field with the bounds
`eq:base-setting` on `Ω'` with a small constant.  Nothing is asked of the field beyond `Ω'`.

The case where `Ω'` is the torus and `Ω` is not is excluded by hypothesis, as the invertibility of
`Δ'` on the torus needs another argument (`exists_RsD_eq_of_fieldBounds_of_units`).  If both are
the torus, there is nothing to prove. -/
theorem exists_RsD_eq_of_fieldBounds {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ Ω Ω' : Set (Tor (ellT S.L S.mT)), Ω ⊆ Ω' → S.IsWide Ω →
        (S.ef ⁻¹' Ω' = Set.univ → S.ef ⁻¹' Ω = Set.univ) →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U → ∀ α : ℝ, 0 ≤ α →
        (L : ℝ) ^ 2 * α ≤ c → WalkLocal.RetainedBaseFieldBounds hG (S.ef ⁻¹' Ω') U α →
        RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) =
          RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω') := by
  obtain ⟨c, hc, h⟩ := exists_Wf_mem_of_fieldBounds (N := N) hG hGc hL
  refine ⟨c, hc, fun S hSL hm hRM Ω Ω' hΩ hw huniv U hU α hα hs hb ↦ ?_⟩
  by_cases hne : S.ef ⁻¹' Ω' = Set.univ
  · rw [hne, huniv hne]
  have hWG := h S hSL hm hRM Ω' (hw.mono hΩ) U hU α hα hs hb
  exact RsD_eq_of_subset_of_ne_univ S hG hΩ (WalkLocal.retained_nested_wide_margin Ω hw) hne
    (fun i x ↦ G.unitary _ (hU i x)) (fun y hy x _ ↦ G.unitary _ (hWG y hy x))
    fun y hy x _ ↦ AverageHolo.carrier_le_complexified G hGc hconn (hWG y hy x)

end BlockFormDirichlet

end CoreLean
