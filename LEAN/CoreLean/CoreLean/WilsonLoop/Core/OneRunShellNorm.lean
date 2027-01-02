module

public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WalkDirichletRegularity
public import CoreLean.WalkVectorDirichletHolderCutoffTests
import CoreLean.MW2e3
import CoreLean.PropagatorsCorGaugeTrivialHolder
import CoreLean.PropagatorsCorGaugeTrivialPointwise
import CoreLean.WalkVectorDirichletMixedHolderConstants
import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.FinerNumbers
import CoreLean.WilsonLoop.Core.SupportedTheorems
import CoreLean.WilsonLoop.GaugeGroup.Connected
import CoreLean.WilsonLoop.Lattice.GaugeTransform

/-!
# From block Hölder estimates to the shell norm

## Main statements

* `holderNormOn_shellSites_le` controls matrix-valued families on the union of nearby blocks.
* `exists_shell_bound_of_cutoff` combines the value and cutoff estimates for arbitrary
  component indices, allowing the value and the gradient to have different indices.
* `exists_shellNorm_Gp_le_of_regular` applies this to the scalar Dirichlet propagator in
  the trivial gauge.

## Implementation notes and references

For [WL] `eq:shell-norm` use Core `thm:propagators`(iv), (v) in the case of
`thm:small-field`. A cutoff which is one on the inner three quarters of the enlarged
block preserves a short pair. For longer pairs use the supremum and unitary transport.
The block comparison uses Core `lem:distance`(ii).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBox SFBounds
  Transports WalkLocal PairConcrete RetainedSmallField

variable {S : SeqDom} {N : ℕ} {G : GaugeGroup N} {β : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

/-- The radius of a block in the fine units of Core `thm:propagators`(v). -/
theorem dinf_le_half_aB_of_mem {y : Bp S} {x : Fine[S]}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.val) y.val) :
    (Blocks.dinf x y.val : ℝ) ≤ aB S y / 2 := by
  have h : 2 * (Blocks.half S.L (S.toDomSeq.sc y.val) : ℝ) + 1 = aB S y := by
    unfold aB
    exact_mod_cast Blocks.two_half_add_one S.L_odd _
  have hx' := (Nat.cast_le (α := ℝ)).mpr (SFBounds.dinf_le_half S hx)
  linarith only [h, hx']

/-- A cutoff for Core `thm:propagators`(v) equal to one at a block site and throughout
a quarter block around that site, simultaneously for every exponent up to one. -/
theorem exists_block_holder_cutoff_of_mem {y : Bp S} {x : Fine[S]}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.val) y.val) :
    ∃ ζ : Fine[S] → ℝ, ζ x = 1 ∧
      (∀ z, (Blocks.d1 x z : ℝ) ≤ aB S y / 4 → ζ z = 1) ∧
      ∀ β : ℝ, β ≤ 1 → BlockHolderCutoff S y β ζ 1 4 := by
  obtain ⟨ζ, hζ, hcut⟩ := exists_block_holder_plateau S y
  have h := dinf_le_half_aB_of_mem (y := y) hx
  have ha := aB_pos S y
  refine ⟨ζ, hζ x (by linarith only [h, ha]), ?_, hcut⟩
  intro z hz
  apply hζ
  have ht : (Blocks.dinf z y.val : ℝ) ≤ Blocks.d1 x z + (Blocks.dinf x y.val : ℝ) := by
    exact_mod_cast (Blocks.dinf_triangle z x y.val).trans
      (add_le_add_left (by rw [Blocks.dinf_comm]; exact Blocks.dinf_le_d1 x z) _)
  linarith only [ht, hz, h]

/-- The block size changes by at most one factor of `L` inside the shell
([WL] `eq:shell-norm`, Core `lem:distance`(ii)). -/
private theorem aB_le_mul_of_near {v y : Bp S} (hR : 21 * S.L ≤ S.R)
    (hd : dB S v y ≤ 8 * S.L) : aB S y ≤ S.L * aB S v := by
  have hRM : 8 * S.L < S.R * S.L ^ S.mM :=
    lt_of_lt_of_le (by have := S.Lpos; omega : 8 * S.L < S.R)
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hs := WalkFamilies.sc_le_succ_of_dF (S := S) (x := v.val) (x' := y.val)
    (lt_of_le_of_lt hd (by exact_mod_cast hRM))
  unfold aB
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hs

/-- The gradient terms of [WL] `eq:shell-norm` from uniform cutoff bounds on neighbouring
blocks. The matrix family can have any finite set of components. -/
theorem holderNormOn_shellSites_le {ι : Type*} [Finite ι] {V : Config N (SequenceAverages.N0 S)}
    (hV : V.IsGaugeField) (hR : 21 * S.L ≤ S.R) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (v : Bp S) (g : ι → Fine[S] → Mat) {H : ℝ} (hH : 0 ≤ H)
    (hcut : ∀ y : Bp S, dB S v y ≤ 8 * S.L → ∀ i (ζ : Fine[S] → ℝ),
      BlockHolderCutoff S y β ζ 1 4 →
      holderNorm S.L (S.toDomSeq.sc y.val) V β (fun _ : Unit ↦ fun x ↦ (ζ x : ℂ) • g i x) +
        ‖fun x ↦ (ζ x : ℂ) • g i x‖ ≤ H) :
    (∀ i, ∀ x ∈ shellSites S v.val, ‖g i x‖ ≤ H) ∧
      holderNormOn S.L (S.toDomSeq.sc v.val) V β g
        (fun _ x z ↦ x ∈ shellSites S v.val ∧ z ∈ shellSites S v.val) ≤
        2 * (4 * (S.L : ℝ)) ^ β * H := by
  have hsup (i : ι) (x : Fine[S]) (hx : x ∈ shellSites S v.val) : ‖g i x‖ ≤ H := by
    obtain ⟨y, hy, hd, hx⟩ := hx
    obtain ⟨ζ, hxζ, -, hζ⟩ := exists_block_holder_cutoff_of_mem (y := ⟨y, hy⟩) hx
    have hc := hcut ⟨y, hy⟩ hd i ζ (hζ β hβ.2)
    have h := (norm_le_pi_norm _ x).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans hc)
    simpa only [hxζ, Complex.ofReal_one, one_smul] using h
  refine ⟨hsup, (holderNormOn_le_iff (by positivity)).2 ?_⟩
  intro i x z γ hp hne _ hγ
  have hx := hsup i x hp.1
  have hz := hsup i z hp.2
  obtain ⟨y, hy, hd, hxy⟩ := hp.1
  let b : Bp S := ⟨y, hy⟩
  have hd' : dB S b v ≤ 8 * S.L := (S.dF_comm y v.val).trans_le hd
  have hv := aB_le_mul_of_near hR hd'
  have ha := aB_pos S v
  have hb := aB_pos S b
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  let d := (Blocks.d1 x z : ℝ)
  have hd₀ : 0 < d := Nat.cast_pos.mpr (Transports.d1_pos hne)
  change (d / aB S v) ^ (-β) * _ ≤ _
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  by_cases hnear : d ≤ aB S b / 4
  · obtain ⟨ζ, hxζ, hzζ, hζ⟩ := exists_block_holder_cutoff_of_mem (y := b) hxy
    have hc := hcut b hd i ζ (hζ β hβ.2)
    have hd₁ : Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc b.val := by
      have h : d ≤ aB S b := by linarith only [hb, hnear]
      unfold d aB at h
      exact_mod_cast h
    have h := (le_holderNorm () hne hd₁ hγ).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hc)
    simp only [hxζ, hzζ z hnear, Complex.ofReal_one, one_smul] at h
    change (d / aB S b) ^ (-β) * _ ≤ H at h
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div] at h
    have hratio : aB S v / d ≤ (4 * S.L) * (aB S b / d) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hv, ha]) hd₀.le
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hratio hβ.1)
      (norm_nonneg _)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) hH)
  · have hratio : aB S v / d ≤ 4 * S.L := by
      rw [div_le_iff₀ hd₀]
      linarith only [hv, mul_le_mul_of_nonneg_left (le_of_not_ge hnear) hL.le]
    have hsub : ‖Ad (V.hol γ) (g i z) - g i x‖ ≤ 2 * H := by
      refine (norm_sub_le _ _).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hol_unitary V hV γ), two_mul]
      exact add_le_add hz hx
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hratio hβ.1) hsub
      (norm_nonneg _) (by positivity)

/-- Exponential decay at a neighbouring block of [WL] `eq:shell-norm`. -/
private theorem exp_neg_mul_dB_le_of_near {v y : Bp S} (w : Bp S) {r r' : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ r') (hd : dB S v y ≤ 8 * S.L) :
    Real.exp (-(r' * dB S y w)) ≤ Real.exp (r * (8 * S.L)) * Real.exp (-(r * dB S v w)) := by
  have ht : dB S v w ≤ 8 * S.L + dB S y w :=
    (S.dF_triangle v.val y.val w.val).trans (add_le_add_left hd _)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ht hr,
    mul_le_mul_of_nonneg_right hr' (dB_nonneg S y w)]

/-- Uniform passage from the physical block estimates of Core `thm:propagators`(iv), (v)
to [WL] `eq:shell-norm`. A sample `p` in the supremum selects a site, a value and a
gradient component. The two block estimates may have different rates. -/
theorem exists_shell_bound_of_cutoff (L : ℕ)
    {r₀ r₁ B₀ B₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      ∀ V : Config N (SequenceAverages.N0 S), V.IsGaugeField →
      ∀ (v w : Bp S) (M : ℝ), 0 ≤ M →
      ∀ {ι κ : Type*} [Finite ι] [Finite κ],
      ∀ (site : κ → Fine[S]) (idx : κ → ι) (u : κ → Mat) (g : ι → Fine[S] → Mat),
      (∀ (y : Bp S) p, site p ∈ Blk S.toDomSeq (S.toDomSeq.sc y.val) y.val →
        ‖u p‖ ≤ B₀ * Real.exp (-(r₀ * dB S y w)) * ((a0 S * aB S y) ^ 2 * M)) →
      (∀ (y : Bp S) i (ζ : Fine[S] → ℝ), BlockHolderCutoff S y β ζ 1 4 →
        holderNorm S.L (S.toDomSeq.sc y.val) V β (fun _ : Unit ↦ fun x ↦ (ζ x : ℂ) • g i x) +
          ‖fun x ↦ (ζ x : ℂ) • g i x‖ ≤
          B₁ * (a0 S * aB S y * Real.exp (-(r₁ * dB S y w)) * M)) →
      RetainedSmallField.supOn (fun p ↦ site p ∈ shellSites S v.val)
        (fun p ↦ (sp S.L S.k (S.toDomSeq.sc v.val))⁻¹ * ‖u p‖ + ‖g (idx p) (site p)‖) +
      holderNormOn S.L (S.toDomSeq.sc v.val) V β g
        (fun _ x z ↦ x ∈ shellSites S v.val ∧ z ∈ shellSites S v.val) ≤
      C * M * sp S.L S.k (S.toDomSeq.sc v.val) * Real.exp (-(min r₀ r₁ * dB S v w)) := by
  let r := min r₀ r₁
  have hr : 0 ≤ r := le_min hr₀ hr₁
  let E := Real.exp (r * (8 * L))
  let A := B₀ * L ^ 2 * E
  let D := B₁ * L * E
  let K := 2 * (4 * (L : ℝ)) ^ β
  have hA : 0 ≤ A := by unfold A E; positivity
  have hD : 0 ≤ D := by unfold D E; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨A + D + K * D + 1, by positivity, ?_⟩
  intro S hL hR V hV v w M hM ι κ _ _ site idx u g hu hg
  subst L
  let s := a0 S * aB S v
  let W := M * s * Real.exp (-(r * dB S v w))
  have h₀ := a0_pos S
  have hs : 0 < s := mul_pos h₀ (aB_pos S v)
  have hW : 0 ≤ W := by unfold W; positivity
  have hscale (y : Bp S) (hd : dB S v y ≤ 8 * S.L) : a0 S * aB S y ≤ S.L * s := by
    unfold s
    rw [mul_left_comm (S.L : ℝ)]
    exact mul_le_mul_of_nonneg_left (aB_le_mul_of_near hR hd) h₀.le
  have hgrad := holderNormOn_shellSites_le hV hR hβ v g (mul_nonneg hD hW) (by
    intro y hd i ζ hζ
    refine (hg y i ζ hζ).trans ?_
    have he := exp_neg_mul_dB_le_of_near w hr (min_le_right _ _) hd
    calc
      _ ≤ B₁ * (S.L * s * (E * Real.exp (-(r * dB S v w))) * M) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul (hscale y hd) he (Real.exp_pos _).le (by positivity)) hM) hB₁
      _ = D * W := by unfold D W; ring)
  rw [sp_eq]
  refine le_trans (add_le_add ((supOn_le_iff (add_nonneg (mul_nonneg hA hW)
    (mul_nonneg hD hW))).2 ?_) hgrad.2) ?_
  · intro p hp
    refine add_le_add ?_ (hgrad.1 _ _ hp)
    obtain ⟨y, hy, hd, hx⟩ := hp
    let b : Bp S := ⟨y, hy⟩
    have he := exp_neg_mul_dB_le_of_near (v := v) (y := b) w hr (min_le_left _ _) hd
    have hb := aB_pos S b
    refine (inv_mul_le_iff₀ hs).2 ((hu b p hx).trans ?_)
    calc
      _ ≤ B₀ * (E * Real.exp (-(r * dB S v w))) * ((S.L * s) ^ 2 * M) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left he hB₀)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hscale b hd) 2) hM)
          (by positivity) (by unfold E; positivity)
      _ = s * (A * W) := by unfold A W; ring
  · change A * W + D * W + K * (D * W) ≤ (A + D + K * D + 1) * M * s *
      Real.exp (-(r * dB S v w))
    rw [mul_assoc _ M, mul_assoc _ (M * s)]
    change _ ≤ _ * W
    rw [add_mul, add_mul, add_mul, mul_assoc K]
    exact le_add_of_nonneg_right (by positivity)

/-- [WL] `eq:shell-norm` for the scalar propagator of Core `thm:small-field` in the trivial
gauge, on a wide Dirichlet domain. The truncated perturbation must give a unitary field,
as for a real gauge field in Supplement `prop:data-operators`(i). The smallness threshold
and the decay rate are independent of the Hölder exponent. -/
theorem exists_shellNorm_Gp_le_of_regular [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a r : ℝ, 0 < a ∧ 0 < r ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → 21 * L ≤ S.R →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' Ω) →
      ∀ (B : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a →
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' Ω) → B μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) RelativeAverage.oneC B α →
      ∀ V : Config N (SequenceAverages.N0 S), V = cfgX (truncD S (S.ef ⁻¹' Ω) B) →
      V.IsGaugeField → ∀ w ∈ detB S.toDomSeq, ∀ f : Form0 N (SequenceAverages.N0 S),
        Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) → ∀ v ∈ detB S.toDomSeq,
        shellNorm S V β (Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' Ω) f) (S.toDomSeq.sc v)
            (shellSites S v) ≤
          C * ‖f‖ * sp S.L S.k (S.toDomSeq.sc v) * Real.exp (-(r * S.dF v w)) := by
  let R := SeqDom.torus L hodd hL
  obtain ⟨m₀, hm₀, a₀, r₀, B₀, ha₀, hr₀, hB₀, hpt⟩ :=
    scalar_propagator_pointwise_of_gauge_trivial R G G.isClosed_mats hG G.isConnected_carrier
  obtain ⟨m₁, -, a₁, r₁, ha₁, hr₁, hhold⟩ :=
    scalar_propagator_first_holder_of_gauge_trivial R G G.isClosed_mats hG G.isConnected_carrier
  refine ⟨max m₀ m₁, hm₀.trans (le_max_left _ _), min a₀ a₁, min r₀ r₁,
    lt_min ha₀ ha₁, lt_min hr₀ hr₁, ?_⟩
  intro β hβ
  obtain ⟨B₁, hB₁, hcut⟩ := hhold β hβ.1.le hβ.2
  have hcoef : 0 ≤ B₁ * (1 + 4) := by positivity
  obtain ⟨C, hC, hshell⟩ := exists_shell_bound_of_cutoff (N := N) L hr₀.le hr₁.le
    hB₀ hcoef (β := β) ⟨hβ.1.le, hβ.2.le⟩
  refine ⟨C, hC, ?_⟩
  intro S hSL hm hR Ω hw B α hα ha hB hreg V he hV w hw' f hf v hv
  have hu (x : Fine[S]) : (1 : Fine[S] → Matˣ) x ∈ G.carrier := G.carrier.one_mem
  rw [← Config.gauge_one RelativeAverage.oneC] at hreg
  have hp := hpt S hSL (max_le_iff.mp hm).1 hR Ω hw 1 hu B α hα (le_min_iff.mp ha).1 hB hreg
  have hc := hcut S hSL (max_le_iff.mp hm).2 hR Ω hw 1 hu B α hα (le_min_iff.mp ha).2 hB hreg
  rw [Config.gauge_one, ← cfgX_eq_moveC_oneC, ← he] at hp hc
  let p : Bp S := ⟨w, hw'⟩
  let u := Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' Ω) f
  have hfm := norm_le_pi_norm f
  have hsupp (z : Fine[S]) (hz : aB S p ≤ (Blocks.dinf z w : ℝ)) : f z = 0 := by
    apply Function.support_subset_iff'.1 hf
    intro hz'
    have h := dinf_le_half_aB_of_mem (y := p) hz'
    exact (not_le_of_gt (half_lt_self (aB_pos S p))) (hz.trans h)
  refine hshell S hSL (by rwa [hSL]) V hV ⟨v, hv⟩ p ‖f‖ (norm_nonneg _)
    (Prod.snd : Fin 4 × Fine[S] → Fine[S]) Prod.fst (fun q ↦ u q.2) (D0 (aC S) V u) ?_ ?_
  · intro y q hx
    exact ((hp y p q.2 hx ‖f‖ (norm_nonneg _)).1 f hfm (Function.support_subset_iff'.1 hf)).1
  · intro y i ζ hζ
    have h := (hc y p β hβ.1.le le_rfl ζ 1 4 zero_le_one (by norm_num) hζ true i ‖f‖
      (norm_nonneg _)).1 f hfm hsupp
    rw [physicalScalarDifference_apply, ite_eq_left rfl] at h
    exact h.1

end CoreLean.WilsonLoop
