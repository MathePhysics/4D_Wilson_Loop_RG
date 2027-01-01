module

public import CoreLean.WilsonLoop.Core.ParameterFieldDecay
public import CoreLean.WilsonLoop.Core.ParameterSourceHolomorphic
public import Mathlib.Analysis.Complex.Schwarz

/-!
# The source term is bounded uniformly in the parameters

Core, `prop:parameter-field`(viii), the first bound of `eq:parameter-source-operators`: the source term `G̃(s)𝔧` is bounded by a multiple of `𝔧`, with one constant for all parameters and all quadruples of the proposition.

* `ParameterFamilies.exists_norm_force_le`: **the uniform bound of the source term**.
* `ParameterFamilies.eventually_isSmallSource`: **small data and sources stay small near a point of a holomorphic family**, in a neighbourhood which does not depend on the parameters.
-/

@[expose] public section

open Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace ParameterFamilies

variable {T : SeqDom} {hG : G.LieInput} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}

/-- **The source term is bounded uniformly** (Core `prop:parameter-field`(viii), the first bound of `eq:parameter-source-operators`, for a source without divergence part): `‖G̃(s)𝔧‖ ≤ M‖𝔧‖` with one number `M` for all parameters and all quadruples of the proposition. -/
theorem exists_norm_force_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N) (𝔧 : Form1 N (SequenceAverages.N0 T)), E.IsDefinedAt Yc σ s Φ → ‖(E.force Yc σ s Φ 𝔧).val‖ ≤ M * ‖𝔧‖ := by
  classical
  obtain ⟨π, hπ⟩ : ∃ π : Form1 N (SequenceAverages.N0 T) →L[ℂ] retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ), π = LinearMap.toContinuousLinearMap (retainedTripleCompress hG (ZSigma E.hD m n Yc σ)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ y : Bp T, (a0 T * aB T y) ^ 3 := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∑ x : Site (SequenceAverages.N0 T), (vectorBlockSpacing T x)⁻¹ := ⟨_, rfl⟩
  have hy₀ (y : Bp T) : 0 ≤ (a0 T * aB T y) ^ 3 := by
    have h₁ : a0 T * aB T y = vectorBlockSpacing T y.1 := by simp only [aB, vectorBlockSpacing]
    rw [h₁]
    exact pow_nonneg (vectorBlockSpacing_pos T y.1).le 3
  have hA₀ : 0 ≤ A := hA ▸ Finset.sum_nonneg fun y _ ↦ hy₀ y
  have hI₀ : 0 ≤ I := hI ▸ Finset.sum_nonneg fun x _ ↦ (inv_pos.2 (vectorBlockSpacing_pos T x)).le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |E.C₁₉| * Real.exp (16 * κ) := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c := hc ▸ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨I * (c * (A * ‖π‖)), mul_nonneg hI₀ (mul_nonneg hc₀ (mul_nonneg hA₀ (norm_nonneg π))), fun s Φ 𝔧 h ↦ ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Form1 N (SequenceAverages.N0 T), g = (retainedTripleCompress hG (ZSigma E.hD m n Yc σ) 𝔧).val := ⟨_, rfl⟩
  have hgn : ‖g‖ ≤ ‖π‖ * ‖𝔧‖ := by
    have h₁ : ‖π 𝔧‖ ≤ ‖π‖ * ‖𝔧‖ := π.le_opNorm 𝔧
    have h₂ : ‖π 𝔧‖ = ‖g‖ := by
      rw [hπ, hg]
      rfl
    rwa [h₂] at h₁
  -- the block norms of the source
  have hzero {ι : Type} [Fintype ι] (X : Set (Site (SequenceAverages.N0 T))) : supSet (fun (_ : ι) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) X = 0 := by
    have h₁ : supSet ((0 : ℂ) • fun (_ : ι) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) X = ‖(0 : ℂ)‖ * supSet (fun (_ : ι) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) X := supSet_smul (S := T) _ X 0
    rwa [zero_smul, norm_zero, zero_mul] at h₁
  have hzero' {ι : Type} (y : Bp T) : localHolder Φ.U E.β (fun (_ : ι) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) y = 0 := by
    have h₁ : localHolder Φ.U E.β ((0 : ℂ) • fun (_ : ι) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) y = ‖(0 : ℂ)‖ * localHolder Φ.U E.β (fun (_ : ι) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) y := localHolder_smul Φ.U E.β _ y 0
    rwa [zero_smul, norm_zero, zero_mul] at h₁
  have hblk (y : Bp T) : (divKind (N := N) (S := T) E.β).blk Φ.U (0, 0, g) y ≤ ‖g‖ := by
    have h₁ : supSet g (blockOf y : Set (Site (SequenceAverages.N0 T))) ≤ ‖g‖ := supSet_le (S := T) g _ (norm_nonneg g) fun x _ ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun μ ↦ (norm_le_pi_norm (g μ) x).trans (norm_le_pi_norm g μ)
    change supSet g (blockOf y : Set (Site (SequenceAverages.N0 T))) + (a0 T * aB T y)⁻¹ * (supSet (fun (_ : Fin 4 × Fin 4) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) (blockTilde y) + localHolder Φ.U E.β (fun (_ : Fin 4 × Fin 4) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) y +
      supSet (fun (_ : Unit) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) (blockTilde y) + localHolder Φ.U E.β (fun (_ : Unit) (_ : Site (SequenceAverages.N0 T)) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) y) ≤ ‖g‖
    rw [hzero, hzero, hzero', hzero', add_zero, add_zero, add_zero, mul_zero, add_zero]
    exact h₁
  have hγ (y : Bp T) : (a0 T * aB T y) ^ 3 * (divKind (N := N) (S := T) E.β).blk Φ.U (0, 0, g) y ≤ A * ‖g‖ :=
    mul_le_mul_of_nonneg (hA ▸ Finset.single_le_sum (f := fun y : Bp T ↦ (a0 T * aB T y) ^ 3) (fun y _ ↦ hy₀ y) (Finset.mem_univ y)) (hblk y) (hy₀ y) (norm_nonneg g)
  -- the bound of the proposition
  have hpf := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hpf
  have hyN (y : Bp T) : yNorm Φ.U E.β (E.force Yc σ s Φ 𝔧).val y ≤ c * (A * ‖g‖) := by
    have h₁ := (hpf h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.2.1.1 (0, 0, g) Set.univ (A * ‖g‖) (mul_nonneg hA₀ (norm_nonneg g)) (fun x hx ↦ absurd (Set.mem_univ x) hx) hγ y 0 le_rfl fun x _ ↦ SeqDom.dF_nonneg T y.1 x
    rw [force, h.green_apply, ← hg]
    refine h₁.trans ?_
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one, hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le) (mul_nonneg hA₀ (norm_nonneg g))
  have hM : 0 ≤ c * (A * ‖g‖) := mul_nonneg hc₀ (mul_nonneg hA₀ (norm_nonneg g))
  have hfin : ‖(E.force Yc σ s Φ 𝔧).val‖ ≤ I * (c * (A * ‖g‖)) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hI₀ hM)).2 fun μ ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg hI₀ hM)).2 fun x ↦ ?_
    have hx : 0 < vectorBlockSpacing T x := vectorBlockSpacing_pos T x
    have h₁ : vectorBlockSpacing T x * ‖fun i ↦ (E.force Yc σ s Φ 𝔧).val i x‖ ≤ c * (A * ‖g‖) := (site_le_yNorm Φ.U E.β (E.force Yc σ s Φ 𝔧).val x).1.trans (hyN _)
    have h₂ : ‖(E.force Yc σ s Φ 𝔧).val μ x‖ ≤ (vectorBlockSpacing T x)⁻¹ * (c * (A * ‖g‖)) := by
      rw [inv_mul_eq_div, le_div_iff₀' hx]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ (E.force Yc σ s Φ 𝔧).val i x) μ) hx.le).trans h₁
    exact h₂.trans (mul_le_mul_of_nonneg_right (hI ▸ Finset.single_le_sum (f := fun x : Site (SequenceAverages.N0 T) ↦ (vectorBlockSpacing T x)⁻¹) (fun x _ ↦ (inv_pos.2 (vectorBlockSpacing_pos T x)).le) (Finset.mem_univ x)) hM)
  refine hfin.trans ?_
  calc I * (c * (A * ‖g‖)) ≤ I * (c * (A * (‖π‖ * ‖𝔧‖))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgn hA₀) hc₀) hI₀
    _ = I * (c * (A * ‖π‖)) * ‖𝔧‖ := by ring

variable {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {Φ : 𝓔 → Quad T N} {𝔧 : 𝓔 → Form1 N (SequenceAverages.N0 T)} {𝔟 : 𝓔 → LBond T → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔}

/-- **Small data and sources stay small near a point of a holomorphic family, uniformly in the parameters** (Core `def:chain-fields`, `prop:parameter-field`(vii), (viii)): let `P` be a set of parameters at which the quadruples near `e₀` are those of the proposition, and let the data and the source be small at `e₀` with the factor `2a` for all parameters in `P`. Then they are small with the factor `a` near `e₀`, in a neighbourhood which does not depend on the parameters. The source terms are bounded uniformly in the parameters and holomorphic, so by the Schwarz lemma they are equicontinuous. -/
theorem eventually_isSmallSource [CompactSpace G.carrier] (hc₁₂ : 0 < E.c₁₂) {P : Set (Tor (ellT T.L T.mT) → ℂ)} {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ e in 𝓝 e₀, ∀ t ∈ P, E.IsDefinedAt Yc σ t (Φ e))
    (h𝔟 : ∀ t ∈ P, E.IsSmallSource Yc σ t (Φ e₀) (2 * a) (𝔧 e₀) (𝔟 e₀))
    (hmem : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 e c ∈ G.lieC)
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀)
    (h𝔧a : ∀ μ x, T.ef x ∈ region T m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    ∀ᶠ e in 𝓝 e₀, ∀ t ∈ P, E.IsSmallSource Yc σ t (Φ e) a (𝔧 e) (𝔟 e) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact .of_forall fun _ t ht ↦ absurd ht (Set.notMem_empty t)
  -- the source cut to the region
  obtain ⟨𝔧', h𝔧'⟩ : ∃ 𝔧' : 𝓔 → Form1 N (SequenceAverages.N0 T), 𝔧' = fun e μ x ↦ if T.ef x ∈ region T m n Yc σ then 𝔧 e μ x else 0 := ⟨_, rfl⟩
  have h𝔧e (e : 𝓔) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ region T m n Yc σ) : 𝔧 e μ x = 𝔧' e μ x := by
    rw [h𝔧']
    exact (ite_eq_left hx).symm
  have h𝔧'a : AnalyticAt ℂ 𝔧' e₀ := by
    refine AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun x ↦ ?_
    rw [h𝔧']
    by_cases hx : T.ef x ∈ region T m n Yc σ
    · simp only [hx, ↓reduceIte]
      exact h𝔧a μ x hx
    · simp only [hx, ↓reduceIte]
      exact analyticAt_const
  -- the source terms on a ball
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N) (𝔧 : Form1 N (SequenceAverages.N0 T)), E.IsDefinedAt Yc σ s Φ → ‖(E.force Yc σ s Φ 𝔧).val‖ ≤ M * ‖𝔧‖ := exists_norm_force_le (E := E) (Yc := Yc) (σ := σ)
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ‖𝔧' e₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : 𝓔 → Prop, Q = fun e ↦ (∀ᶠ e' in 𝓝 e, ∀ t ∈ P, E.IsDefinedAt Yc σ t (Φ e')) ∧ (∀ᶠ e' in 𝓝 e, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e').U μ x ∈ G.complexified) ∧
      (∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Matrix (Fin N) (Fin N) ℂ)) e) ∧
      (∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ → x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e) ∧
      (∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e) ∧ (∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e) ∧ AnalyticAt ℂ 𝔧' e ∧ ‖𝔧' e‖ ≤ J := ⟨_, rfl⟩
  have hnear : ∀ᶠ e in 𝓝 e₀, Q e := by
    rw [hQ]
    refine h.eventually_nhds.and (hU.eventually_nhds.and (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (h𝔧'a.eventually_analyticAt.and ?_))))))
    · exact eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h₁ ↦ eventually_imp_distrib_left.2 fun h₂ ↦ (hUa μ x h₁ h₂).eventually_analyticAt
    · exact eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h₁ ↦ eventually_imp_distrib_left.2 fun h₂ ↦ eventually_imp_distrib_left.2 fun h₃ ↦ eventually_imp_distrib_left.2 fun h₄ ↦ (hKa μ ν x h₁ h₂ h₃ h₄).eventually_analyticAt
    · exact eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h₁ ↦ (hψa x h₁).eventually_analyticAt
    · exact eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h₁ ↦ eventually_imp_distrib_left.2 fun h₂ ↦ (hpa μ x h₁ h₂).eventually_analyticAt
    · exact (h𝔧'a.continuousAt.norm.eventually_lt_const (show ‖𝔧' e₀‖ < J by rw [hJ]; exact lt_add_one _)).mono fun _ he ↦ he.le
  obtain ⟨r, hr, hQr⟩ : ∃ r > 0, ∀ e ∈ ball e₀ r, Q e := Metric.eventually_nhds_iff_ball.1 hnear
  have hball (e : 𝓔) (he : e ∈ ball e₀ r) : (∀ᶠ e' in 𝓝 e, ∀ t ∈ P, E.IsDefinedAt Yc σ t (Φ e')) ∧ (∀ᶠ e' in 𝓝 e, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e').U μ x ∈ G.complexified) ∧
      (∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Matrix (Fin N) (Fin N) ℂ)) e) ∧
      (∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ → x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e) ∧
      (∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e) ∧ (∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e) ∧ AnalyticAt ℂ 𝔧' e ∧ ‖𝔧' e‖ ≤ J := by
    have h₁ : Q e := hQr e he
    rwa [hQ] at h₁
  obtain ⟨g, hg⟩ : ∃ g : (Tor (ellT T.L T.mT) → ℂ) → 𝓔 → Form1 N (SequenceAverages.N0 T), g = fun t e ↦ (E.force Yc σ t (Φ e) (𝔧' e)).val := ⟨_, rfl⟩
  have hgM (t : Tor (ellT T.L T.mT) → ℂ) (ht : t ∈ P) (e : 𝓔) (he : e ∈ ball e₀ r) : ‖g t e‖ ≤ M * J := by
    have h₁ : E.IsDefinedAt Yc σ t (Φ e) := (hball e he).1.self_of_nhds t ht
    have h₂ : ‖𝔧' e‖ ≤ J := (hball e he).2.2.2.2.2.2.2
    rw [hg]
    exact (hM t (Φ e) (𝔧' e) h₁).trans (mul_le_mul_of_nonneg_left h₂ hM₀)
  have hgd (t : Tor (ellT T.L T.mT) → ℂ) (ht : t ∈ P) : DifferentiableOn ℂ (g t) (ball e₀ r) := fun e he ↦ by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ : (∀ᶠ e' in 𝓝 e, ∀ t ∈ P, E.IsDefinedAt Yc σ t (Φ e')) ∧ (∀ᶠ e' in 𝓝 e, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e').U μ x ∈ G.complexified) ∧
      (∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Matrix (Fin N) (Fin N) ℂ)) e) ∧
      (∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ → x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e) ∧
      (∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e) ∧ (∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e) ∧ AnalyticAt ℂ 𝔧' e ∧ ‖𝔧' e‖ ≤ J := hball e he
    have h₈ : AnalyticAt ℂ (fun e ↦ E.force Yc σ t (Φ e) (𝔧' e)) e :=
      analyticAt_force (E := E) (Yc := Yc) (σ := σ) (s := fun _ ↦ t) (Φ := Φ) (𝔧 := 𝔧') (e₀ := e) (h₁.mono fun _ h ↦ h t ht) h₂ (fun _ _ ↦ analyticAt_const) h₃ h₄ h₅ h₆ fun μ x _ ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h₇ μ) x
    have h₉ : AnalyticAt ℂ (g t) e := by
      rw [hg]
      exact ((Submodule.subtypeL (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))).analyticAt _).comp h₈
    exact h₉.differentiableAt.differentiableWithinAt
  have he₀ : e₀ ∈ ball e₀ r := mem_ball_self hr
  have hlip (t : Tor (ellT T.L T.mT) → ℂ) (ht : t ∈ P) (e : 𝓔) (he : e ∈ ball e₀ r) : dist (g t e) (g t e₀) ≤ 2 * (M * J) / r * dist e e₀ := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (hgd t ht) (fun e' he' ↦ ?_) he
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hgM t ht e' he', hgM t ht e₀ he₀])
  -- the configurations near the point
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T), v₀ = (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) := ⟨_, rfl⟩
  obtain ⟨w, hwa, hw₀, hwΦ⟩ : ∃ w : 𝓔 → lieQuads (T := T) hG, AnalyticAt ℂ w e₀ ∧ w e₀ = 0 ∧ ∀ᶠ e in 𝓝 e₀, (Φ e).EqOn (Quad.move (S := T) (Φ e₀).U (v₀ + (lieQuads (T := T) hG).subtypeL (w e))) (YSigma (S := T) m n Yc σ) := by
    obtain ⟨w, h₁, h₂, -, h₃⟩ : ∃ w : 𝓔 → lieQuads (T := T) hG, AnalyticAt ℂ w e₀ ∧ w e₀ = 0 ∧ ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) ∈ lieQuads (T := T) hG ∧
        ∀ᶠ e in 𝓝 e₀, (Φ e).EqOn (Quad.move (S := T) (Φ e₀).U ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) + (w e : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)))) (YSigma (S := T) m n Yc σ) ∧
          ∀ t : Tor (ellT T.L T.mT) → ℂ, E.IsDefinedAt Yc σ t (Φ e) → E.IsDefinedAt Yc σ t (Quad.move (S := T) (Φ e₀).U ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) + (w e : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)))) := exists_analyticAt_lieQuads (E := E) (Yc := Yc) (σ := σ) (Φ := Φ) (e₀ := e₀) (h.mono fun _ h ↦ ⟨(h t₀ ht₀).lie, (h t₀ ht₀).skew⟩) hU hUa hKa hψa hpa
    rw [hv₀]
    exact ⟨w, h₁, h₂, h₃.mono fun _ h ↦ h.1⟩
  obtain ⟨A, hA⟩ : ∃ A : 𝓔 → Form1 N (SequenceAverages.N0 T), A = fun e ↦ ((SequenceAverages.a0 T : ℝ) : ℂ) • (v₀ + (lieQuads (T := T) hG).subtypeL (w e)).1 := ⟨_, rfl⟩
  have hAc : ContinuousAt A e₀ := by
    have h₁ : ContinuousAt (fun e ↦ (lieQuads (T := T) hG).subtypeL (w e)) e₀ := ContinuousAt.comp (g := fun w : lieQuads (T := T) hG ↦ (lieQuads (T := T) hG).subtypeL w) (f := w) (x := e₀) (lieQuads (T := T) hG).subtypeL.continuous.continuousAt hwa.continuousAt
    have h₂ : ContinuousAt (fun e ↦ (v₀ + (lieQuads (T := T) hG).subtypeL (w e)).1) e₀ := ContinuousAt.comp (g := fun q : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ q.1) (f := fun e ↦ v₀ + (lieQuads (T := T) hG).subtypeL (w e)) (x := e₀) continuous_fst.continuousAt (continuousAt_const.add h₁)
    rw [hA]
    exact h₂.const_smul ((SequenceAverages.a0 T : ℝ) : ℂ)
  have hA₀ : AverageHolo.moveC (Φ e₀).U (A e₀) = (Φ e₀).U := by
    have h₁ : (Quad.move (S := T) (Φ e₀).U v₀).U = (Φ e₀).U := by rw [hv₀, Quad.move_zero_eq]
    rw [hA]
    beta_reduce
    rw [hw₀, map_zero, add_zero]
    exact h₁
  -- the norms, for the source terms in a compact set
  obtain ⟨S, hS⟩ : ∃ S : Set (Form1 N (SequenceAverages.N0 T)), S = closedBall 0 (M * J) ∩ {B | Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀)) + landauFieldNorm (Φ e₀).U (fun _ ↦ 1) B) ≤ E.c₁₂ / (2 * a)} := ⟨_, rfl⟩
  have hScomp : IsCompact S := by
    rw [hS]
    exact (isCompact_closedBall 0 (M * J)).inter_right (isClosed_le (continuous_const.mul (continuous_const.add (landauFieldNorm_one_continuous (Φ e₀).U))) continuous_const)
  have hrowa : AnalyticAt ℂ (fun e ↦ rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) e₀ := AnalyticAt.pi fun c ↦ h𝔟a c.1 c.2
  have hrow : ContinuousAt (fun e ↦ rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) e₀ := hrowa.continuousAt
  have htube : ∀ᶠ q in 𝓝 ((e₀, 0) : 𝓔 × Form1 N (SequenceAverages.N0 T)), ∀ B ∈ S, Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 q.1)) + landauFieldNorm (AverageHolo.moveC (Φ e₀).U (A q.1)) (fun _ ↦ 1) (B + q.2)) < E.c₁₂ / a := by
    refine hScomp.eventually_forall_of_forall_eventually fun B hB ↦ ?_
    have h₁ : ContinuousAt (fun q : Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ landauFieldNorm (AverageHolo.moveC (Φ e₀).U q.1) (fun _ ↦ 1) q.2) (A e₀, B) :=
      continuousAt_landauFieldNorm (S := T) (E := Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) (V := fun q ↦ AverageHolo.moveC (Φ e₀).U q.1) (Y := fun q ↦ q.2) (q₀ := (A e₀, B))
        (fun μ x ↦ ContinuousAt.comp (g := fun B : Form1 N (SequenceAverages.N0 T) ↦ ((AverageHolo.moveC (Φ e₀).U B μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (f := fun q : Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ q.1) (x := (A e₀, B))
          (RelativeAverage.moveC_analyticAt (Φ e₀).U (A e₀) μ x).continuousAt continuous_fst.continuousAt) continuous_snd.continuousAt
    have h₂ : ContinuousAt (fun z : (𝓔 × Form1 N (SequenceAverages.N0 T)) × Form1 N (SequenceAverages.N0 T) ↦ (A z.1.1, z.2 + z.1.2)) ((e₀, 0), B) :=
      (ContinuousAt.comp (g := A) (f := fun z : (𝓔 × Form1 N (SequenceAverages.N0 T)) × Form1 N (SequenceAverages.N0 T) ↦ z.1.1) (x := ((e₀, 0), B)) hAc (continuous_fst.comp continuous_fst).continuousAt).prodMk (continuous_snd.add (continuous_snd.comp continuous_fst)).continuousAt
    have h₃ : ContinuousAt (fun z : (𝓔 × Form1 N (SequenceAverages.N0 T)) × Form1 N (SequenceAverages.N0 T) ↦ landauFieldNorm (AverageHolo.moveC (Φ e₀).U (A z.1.1)) (fun _ ↦ 1) (z.2 + z.1.2)) ((e₀, 0), B) :=
      ContinuousAt.comp_of_eq (g := fun q : Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ landauFieldNorm (AverageHolo.moveC (Φ e₀).U q.1) (fun _ ↦ 1) q.2) (f := fun z : (𝓔 × Form1 N (SequenceAverages.N0 T)) × Form1 N (SequenceAverages.N0 T) ↦ (A z.1.1, z.2 + z.1.2)) (x := ((e₀, 0), B)) (y := (A e₀, B)) h₁ h₂ (by rw [add_zero])
    have h₄ : ContinuousAt (fun z : (𝓔 × Form1 N (SequenceAverages.N0 T)) × Form1 N (SequenceAverages.N0 T) ↦ retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 z.1.1))) ((e₀, 0), B) :=
      ContinuousAt.comp (g := fun e ↦ retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e))) (f := fun z : (𝓔 × Form1 N (SequenceAverages.N0 T)) × Form1 N (SequenceAverages.N0 T) ↦ z.1.1) (x := ((e₀, 0), B))
        (ContinuousAt.comp (g := fun ν : retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ ↦ retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν) (f := fun e ↦ rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) (x := e₀) (continuous_retainedTripleSetLayerNorm (Z := ZSigma E.hD m n Yc σ) (fun _ ↦ 1)).continuousAt hrow) (continuous_fst.comp continuous_fst).continuousAt
    have h₅ : ContinuousAt (fun z : (𝓔 × Form1 N (SequenceAverages.N0 T)) × Form1 N (SequenceAverages.N0 T) ↦ Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 z.1.1)) + landauFieldNorm (AverageHolo.moveC (Φ e₀).U (A z.1.1)) (fun _ ↦ 1) (z.2 + z.1.2))) ((e₀, 0), B) := continuousAt_const.mul (h₄.add h₃)
    refine h₅.eventually_lt_const ?_
    beta_reduce
    rw [add_zero, hA₀]
    have h₆ : Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀)) + landauFieldNorm (Φ e₀).U (fun _ ↦ 1) B) ≤ E.c₁₂ / (2 * a) := by
      rw [hS] at hB
      exact hB.2
    refine h₆.trans_lt ?_
    rw [div_lt_div_iff_of_pos_left hc₁₂ (mul_pos two_pos ha) ha]
    linarith only [ha]
  -- the neighbourhood
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ q ∈ ball ((e₀, 0) : 𝓔 × Form1 N (SequenceAverages.N0 T)) δ, ∀ B ∈ S, Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 q.1)) + landauFieldNorm (AverageHolo.moveC (Φ e₀).U (A q.1)) (fun _ ↦ 1) (B + q.2)) < E.c₁₂ / a := Metric.eventually_nhds_iff_ball.1 htube
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * (M * J) / r := ⟨_, rfl⟩
  have hLc : ContinuousAt (fun e ↦ L * dist e e₀) e₀ := (continuous_const.mul (continuous_id.dist continuous_const)).continuousAt
  have hLδ : ∀ᶠ e in 𝓝 e₀, L * dist e e₀ < δ := hLc.eventually_lt_const (by beta_reduce; rw [dist_self, mul_zero]; exact hδ)
  filter_upwards [hwΦ, hmem, hLδ, ball_mem_nhds e₀ hδ, ball_mem_nhds e₀ hr] with e he hme hLe heδ her t ht
  have hdt : E.IsDefinedAt Yc σ t (Φ e) := (hball e her).1.self_of_nhds t ht
  have hf (e' : 𝓔) (hd : E.IsDefinedAt Yc σ t (Φ e')) : (E.force Yc σ t (Φ e') (𝔧 e')).val = g t e' := by
    rw [hg]
    exact congrArg Subtype.val (force_congr (E := E) (Yc := Yc) (σ := σ) (s := t) (s' := t) (Φ := Φ e') (Φ' := Φ e') (𝔧 := 𝔧 e') (𝔧' := 𝔧' e') hd hd ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) (h𝔧e e'))
  have hgS : g t e₀ ∈ S := by
    rw [hS]
    refine ⟨mem_closedBall_zero_iff.2 (hgM t ht e₀ he₀), ?_⟩
    have h₁ : 2 * a * (Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀)) + landauFieldNorm (Φ e₀).U (fun _ ↦ 1) (g t e₀))) ≤ E.c₁₂ := by
      rw [← hf e₀ ((hball e₀ he₀).1.self_of_nhds t ht), ← mul_assoc]
      exact (h𝔟 t ht).le
    exact (le_div_iff₀' (mul_pos two_pos ha)).2 h₁
  have hq : ((e, g t e - g t e₀) : 𝓔 × Form1 N (SequenceAverages.N0 T)) ∈ ball ((e₀, 0) : 𝓔 × Form1 N (SequenceAverages.N0 T)) δ := by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt (mem_ball.1 heδ) ?_
    rw [dist_zero_right, ← dist_eq_norm]
    exact ((hlip t ht e her).trans_eq (by rw [hL])).trans_lt hLe
  have h₁ : Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) + landauFieldNorm (AverageHolo.moveC (Φ e₀).U (A e)) (fun _ ↦ 1) (g t e)) < E.c₁₂ / a := by
    have h₂ : Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) + landauFieldNorm (AverageHolo.moveC (Φ e₀).U (A e)) (fun _ ↦ 1) (g t e₀ + (g t e - g t e₀))) < E.c₁₂ / a := hδt (e, g t e - g t e₀) hq (g t e₀) hgS
    rwa [add_sub_cancel] at h₂
  refine ⟨hme, ?_⟩
  have h₂ : landauFieldNorm (Φ e).U (fun _ ↦ 1) (E.force Yc σ t (Φ e) (𝔧 e)).val ≤ landauFieldNorm (AverageHolo.moveC (Φ e₀).U (A e)) (fun _ ↦ 1) (g t e) := by
    have h₃ : landauFieldNorm (Φ e).U (fun _ ↦ 1) (E.force Yc σ t (Φ e) (𝔧 e)).val ≤ landauFieldNorm (Quad.move (S := T) (Φ e₀).U (v₀ + (lieQuads (T := T) hG).subtypeL (w e))).U (fun _ ↦ 1) (E.force Yc σ t (Φ e) (𝔧 e)).val := landauFieldNorm_le_of_eqOn (E := E) (Yc := Yc) (σ := σ) (Φ := Φ e) (Φ' := Quad.move (S := T) (Φ e₀).U (v₀ + (lieQuads (T := T) hG).subtypeL (w e))) he (E.force Yc σ t (Φ e) (𝔧 e))
    rw [hf e hdt] at h₃ ⊢
    rw [hA]
    exact h₃
  have h₄ : Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) + landauFieldNorm (Φ e).U (fun _ ↦ 1) (E.force Yc σ t (Φ e) (𝔧 e)).val) ≤ E.c₁₂ / a :=
    (mul_le_mul_of_nonneg_left (add_le_add_right h₂ _) (Real.exp_pos _).le).trans h₁.le
  rw [mul_assoc]
  exact (le_div_iff₀' ha).1 h₄

end ParameterFamilies

end CoreLean.WilsonLoop

end
