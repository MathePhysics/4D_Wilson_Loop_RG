module

public import CoreLean.ChartLocal
public import CoreLean.NC2b
public import CoreLean.RealFormIdentity
public import CoreLean.WardIdentities

/-!
# Ward identities in logarithmic coordinates on a finite graph

## Main statement

* `exists_wardData_of_real_gauge` gives the data of Core `lem:ward` for a holomorphic
  function of unit fields invariant under real gauge transformations near zero.

## Implementation notes

We use the matrix logarithm to extend the function to configurations near the identity.
Only the restriction to fields with values in the real Lie algebra has to be invariant. The
product formula keeps the transformed logarithms in the complexified Lie algebra, and the identity
theorem, in the parameter and the field together, extends the invariance to complex ones.

## References

Core `lem:product`, `lem:real-points`, `lem:ward`, `lem:cell-energy` and `lem:cell-smooth`.
-/

@[expose] public section

open Filter Metric NormedSpace Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Ward

variable {N : ℕ} {G : GaugeGroup N}
  {Bd St : Type*} [Fintype Bd] [Fintype St]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The logarithm of the transform of one bond belongs to the complexified Lie algebra
(Core `lem:product`, as used in `lem:ward`). -/
private theorem log_gauge_mem_lieC (hG : G.LieInput) {L B R : Mat}
    (hL : L ∈ G.lieC) (hB : B ∈ G.lieC) (hR : R ∈ G.lieC)
    (hs : RetainedNear.GaugeSmall L B R) :
    Complex.I⁻¹ • LogM (exp (Complex.I • L) * exp (Complex.I • B) *
      exp (-(Complex.I • R))) ∈ G.lieC := by
  have h : ‖L‖ + ‖B‖ < Real.log 2 := by
    linarith only [hs.1, hs.2.1, log_two_gt_eighth]
  rw [← exp_I_psi h, ← smul_neg, ← psi_eq_Log]
  exact (RetainedNear.gauge_value_mem hG hL hB hR hs).1

/-- Joint holomorphy of the gauge transform in the parameter and the unit field
(Core `lem:ward`, before differentiation). -/
private theorem analyticAt_gauge_expI {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (mn pl : Bd → St) (p : (St → 𝔸) × (Bd → 𝔸)) :
    AnalyticAt ℂ (fun q : (St → 𝔸) × (Bd → 𝔸) ↦ gauge mn pl q.1 (expI q.2)) p := by
  refine analyticAt_pi_iff.mpr fun b ↦ ?_
  have hv (x : St) : AnalyticAt ℂ (fun q : (St → 𝔸) × (Bd → 𝔸) ↦ Complex.I • q.1 x) p :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : St ↦ 𝔸) x).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt p).const_smul (c := Complex.I)
  have hB : AnalyticAt ℂ (fun q : (St → 𝔸) × (Bd → 𝔸) ↦ Complex.I • q.2 b) p :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Bd ↦ 𝔸) b).comp
      (ContinuousLinearMap.snd ℂ _ _)).analyticAt p).const_smul (c := Complex.I)
  exact (((exp_analytic _).comp (hv (mn b))).mul ((exp_analytic _).comp hB)).mul
    ((exp_analytic _).comp (hv (pl b)).neg)

/-- **The identity theorem for two families of Lie algebra variables**: two holomorphic functions
on a polydisc of pairs of families, which agree at the pairs with values in `𝔤`, agree at the pairs
with values in `𝔤^c` (Core `lem:real-points`). -/
private theorem eq_of_real_polydisc_prod (hG : G.LieInput) {r : ℝ}
    {f g : (St → Mat) × (Bd → Mat) → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (hreal : ∀ p ∈ ball (0 : (St → Mat) × (Bd → Mat)) r, (∀ x, p.1 x ∈ G.lie) →
      (∀ b, p.2 b ∈ G.lie) → f p = g p)
    {p : (St → Mat) × (Bd → Mat)} (hp : p ∈ ball 0 r) (hp₁ : ∀ x, p.1 x ∈ G.lieC)
    (hp₂ : ∀ b, p.2 b ∈ G.lieC) : f p = g p := by
  let P : (St ⊕ Bd → Mat) →L[ℂ] (St → Mat) × (Bd → Mat) :=
    (ContinuousLinearMap.pi fun x ↦ .proj (Sum.inl x)).prod
      (ContinuousLinearMap.pi fun b ↦ .proj (Sum.inr b))
  have hP : MapsTo P (ball 0 r) (ball 0 r) := fun v hv ↦ by
    rw [mem_ball_zero_iff] at hv ⊢
    exact (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun x ↦ norm_le_pi_norm v (.inl x))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun b ↦ norm_le_pi_norm v (.inr b))).trans_lt hv
  rw [mem_ball_zero_iff] at hp
  refine RemainderLocal.eq_of_real_polydisc hG (f := f ∘ P) (g := g ∘ P)
    (hf.comp (P.analyticOnNhd _) hP) (hg.comp (P.analyticOnNhd _) hP)
    (fun v hv hvr ↦ hreal _ (hP hvr) (fun x ↦ hv (.inl x)) fun b ↦ hv (.inr b))
    (Sum.elim p.1 p.2) (Sum.rec hp₁ hp₂) (mem_ball_zero_iff.2 ?_)
  exact (pi_norm_lt_iff ((norm_nonneg _).trans_lt hp)).2
    (Sum.rec (fun x ↦ ((norm_le_pi_norm p.1 x).trans (norm_fst_le p)).trans_lt hp)
      fun b ↦ ((norm_le_pi_norm p.2 b).trans (norm_snd_le p)).trans_lt hp)

/-- **Ward data in logarithmic coordinates** (Core `lem:ward`). On any finite graph, suppose that
near zero the values of `F` at a field with values in the real Lie algebra and at a complex Lie
algebra field agree whenever their exponentials are related by a real gauge transformation. Then all
derivatives of `F` at zero are the Ward forms. No closedness assumption on the group is needed. -/
theorem exists_wardData_of_real_gauge (hG : G.LieInput) (mn pl : Bd → St)
    {F : (Bd → Mat) → ℂ} (hF : AnalyticAt ℂ F 0)
    (hinv : ∀ᶠ p : (Bd → Mat) × (Bd → Mat) in 𝓝 0,
      (∀ b, p.1 b ∈ G.lie) → (∀ b, p.2 b ∈ G.lieC) →
      ∀ l : St → Mat, (∀ x, l x ∈ G.lie) →
        expI p.2 = gauge mn pl l (expI p.1) → F p.2 = F p.1) :
    ∃ W : WardData Mat Bd St, W.mn = mn ∧ W.pl = pl ∧ W.gc = G.lieCSubmodule hG ∧
      ∀ n, W.D n = iteratedFDeriv ℂ n F 0 := by
  let L : (Bd → Mat) → Bd → Mat := fun U b ↦ Complex.I⁻¹ • LogM (U b)
  have hL : AnalyticAt ℂ L 1 := by
    refine analyticAt_pi_iff.mpr fun b ↦ ?_
    have he := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Bd ↦ Mat) b).analyticAt 1
    exact ((analyticOnNhd_LogM _ (by simp)).comp he).const_smul (c := Complex.I⁻¹)
  have hL1 : L 1 = 0 := by funext b; simp [L, LogM_one]
  have hE : AnalyticAt ℂ (F ∘ L) 1 := (show AnalyticAt ℂ F (L 1) by rwa [hL1]).comp hL
  obtain ⟨r, hr, han⟩ := hE.exists_ball_analyticOnNhd
  -- Work on a common neighbourhood of the gauge parameter and the field.
  let U := fun p : (St → Mat) × (Bd → Mat) ↦ gauge mn pl p.1 (expI p.2)
  have hu : Tendsto U (𝓝 0) (𝓝 1) := by
    have h0 : U 0 = 1 := by funext b; simp [U, Ward.gauge, expI]
    rw [← h0]
    exact (analyticAt_gauge_expI mn pl 0).continuousAt
  have hpair : Tendsto (fun p ↦ (p.2, L (U p))) (𝓝 0) (𝓝 0) := by
    have hl := hL.continuousAt.tendsto.comp hu
    rw [hL1] at hl
    exact (continuous_snd.tendsto _).prodMk_nhds hl
  have hsmall := (hpair.eventually hinv).and (hu.eventually
    (ball_mem_nhds _ (lt_min hr zero_lt_one)))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hsmall
  let ε := min δ (1 / 64)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hlog : ∀ B : Bd → Mat, ‖B‖ < ε → L (expI B) = B := by
    intro B hB
    funext b
    have hb := (norm_le_pi_norm B b).trans_lt (hB.trans_le (min_le_right _ _))
    change Complex.I⁻¹ • LogM (exp (Complex.I • B b)) = _
    rw [LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [hb, log_two_gt_eighth]),
      inv_smul_smul₀ Complex.I_ne_zero]
  have hward : ∀ (B : Bd → Mat) (l : St → Mat), (∀ b, B b ∈ G.lieC) →
      (∀ x, l x ∈ G.lieC) → ‖B‖ < ε → ‖l‖ < ε →
      (F ∘ L) (gauge mn pl l (expI B)) = (F ∘ L) (expI B) := by
    intro B l hB hl hBn hln
    have hs (p : (St → Mat) × (Bd → Mat)) (hp : p ∈ ball 0 ε) :=
      hd (y := p) (by rw [← mem_ball]; exact ball_subset_ball (min_le_left _ _) hp)
    have hU₀ (B : Bd → Mat) : U (0, B) = expI B := by funext b; simp [U, Ward.gauge]
    have hUa : AnalyticOnNhd ℂ (fun p ↦ (F ∘ L) (U p)) (ball 0 ε) := fun p hp ↦
      AnalyticAt.comp (f := U) (han _ (ball_subset_ball (min_le_left _ _) (hs p hp).2))
        (analyticAt_gauge_expI mn pl p)
    have hpr : MapsTo (fun p : (St → Mat) × (Bd → Mat) ↦ ((0 : St → Mat), p.2))
        (ball 0 ε) (ball 0 ε) := fun p hp ↦ by
      rw [mem_ball_zero_iff] at hp ⊢
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      exact (norm_snd_le p).trans_lt hp
    have hlB : (l, B) ∈ ball (0 : (St → Mat) × (Bd → Mat)) ε :=
      mem_ball_zero_iff.2 (max_lt hln hBn)
    refine (eq_of_real_polydisc_prod hG hUa (hUa.comp (fun p _ ↦
      analyticAt_const.prod analyticAt_snd) hpr) ?_ hlB hl hB).trans (congrArg (F ∘ L) (hU₀ B))
    intro p hp hp₁ hp₂
    have hpn := mem_ball_zero_iff.1 hp
    have hsm := hpn.le.trans (min_le_right _ _)
    have h₁ (x) : ‖p.1 x‖ ≤ 1 / 64 := ((norm_le_pi_norm _ x).trans (norm_fst_le p)).trans hsm
    have h₂ (b) : ‖p.2 b‖ ≤ 1 / 64 := ((norm_le_pi_norm _ b).trans (norm_snd_le p)).trans hsm
    change F (L (U p)) = F (L (U (0, p.2)))
    rw [hU₀, hlog _ ((norm_snd_le p).trans_lt hpn)]
    refine (hs p hp).1 hp₂ (fun b ↦ ?_) p.1 hp₁ ?_
    · exact log_gauge_mem_lieC hG (G.lie_subset_lieC (hp₁ _)) (G.lie_subset_lieC (hp₂ b))
        (G.lie_subset_lieC (hp₁ _)) ⟨h₁ _, h₂ b, h₁ _⟩
    · funext b
      have hu' : ‖U p - 1‖ < 1 := by
        rw [← dist_eq_norm]
        exact (show dist (U p) 1 < min r 1 from (hs p hp).2).trans_le (min_le_right _ _)
      change exp (Complex.I • Complex.I⁻¹ • LogM (U p b)) = U p b
      rw [smul_inv_smul₀ Complex.I_ne_zero]
      exact exp_LogM ((norm_le_pi_norm (U p - 1) b).trans_lt hu')
  refine ⟨{ mn := mn, pl := pl, gc := G.lieCSubmodule hG
            gc_lie := fun _ ha _ hc ↦ GaugeGroup.commutator_mem_lieC hG ha hc
            E := F ∘ L, ρ := r, ε := ε, ρ_pos := hr, ε_pos := hε
            analytic := han, inv := hward }, rfl, rfl, rfl, ?_⟩
  have heq : (F ∘ L) ∘ expI =ᶠ[𝓝 0] F := by
    filter_upwards [ball_mem_nhds 0 hε] with B hB
    exact congrArg F (hlog B (mem_ball_zero_iff.mp hB))
  exact fun n ↦ (heq.iteratedFDeriv ℂ n).eq_of_nhds

end CoreLean.WilsonLoop
