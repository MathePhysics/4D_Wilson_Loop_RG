module

public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.TrivialCoordinates
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

/-!
# The argument of an operation on the joining segment

Core, `def:evaluation-pairs`, `lem:base-current` and `prop:chain-membership`(iii).
The argument and the form of its base vary over one real gauge field.
The second entry of the argument and the current of the base need not agree.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete WalkFamilies RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG S} {ρ : StepRadii} {α : ℕ → ℝ}
  {𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S))
    (Config N (SequenceAverages.N0 S))}
  {p : PairData S N}

/-- At one member the base field is determined on the bonds by its form.
The second forms for its current are those of `BaseCurrent` (`lem:base-current`).
The minimiser and the exponential may have different continuations. -/
theorem outerArgumentAt {F : BaseForms N S}
    (hp : (p, F) ∈ formedSet Q ρ (stepRoots hG S α 𝔅) .strict) :
    let W := expMul (aC S) F.base p.U
    selfRoot hG S p.j p.Ω p.X p.U ∈ criticalRoots hG S α 𝔅 ∧
    IsLayerRegular hG S ρ.Kreg (fun i ↦ ρ.factor .strict p.j i * ρ.reg i) p ∧
    IsBaseForm G ((1 + Q.βd) / 2) p.Ω p.j p.X
      (fun i ↦ ρ.factor .strict p.j i * ρ.ρ₁ i) W p.U F.base ∧
    (∃ V, (V = p.U ∨ 𝔅.holds p.j p.Ω p.X p.U V) ∧
      ∀ μ, ∀ x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S p.X) μ,
        V μ x = W μ x) ∧
    ∃ K ψ q, ExplicitConditions S G Q.βd p.Ω p.j p.X (ρ.factor .strict p.j)
      ρ.ρ₀ ρ.ρ₁ ρ.CJ p.Ub (current (aC S) hG W) p.U F.A K ψ q := by
  intro W
  rcases hp with ⟨⟨r, tw, R, hset, hform⟩, he⟩
  rcases hset.formed.shape with ⟨hr, hb, hu, -⟩
  have hV : r.W = p.U ∨ 𝔅.holds p.j p.Ω p.X p.U r.W := by
    rw [hu]
    exact hr.2.2.2.2.imp_right fun h ↦ 𝔅.mono (j' := p.j) (Ω' := p.Ω) (X' := p.X)
      h hb.scale hb.seq hb.set
  have hrep : ∀ μ, ∀ x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S p.X) μ,
      r.W μ x = W μ x := hform.form.rep
  refine ⟨?_, hform.regular, { hform.form with rep := fun _ _ _ ↦ rfl },
    ⟨r.W, hV, hrep⟩, ?_⟩
  · rw [hu]
    exact (exists_of_mem_stepRoots (S := S) (α := α) (hG := hG)
      (r := ⟨r.P.restrict p.j p.Ω p.X, r.W, r.R.restrict p.j p.Ω p.X, r.WR⟩) 𝔅
      (restrict_mem_stepRoots (S := S) (r := r) (α := α) (hG := hG) (j := p.j)
        (Ω := p.Ω) (X := p.X) 𝔅 hr hb)).1
  · rcases hset.base with ⟨K, ψ, q, hq⟩
    refine ⟨K, ψ, q, he.rep, he.real_mem, he.pair_mem, he.form_mem, he.plaq_real,
      he.plaq_pair, he.form_sup, he.form_grad, hq.K_mem, hq.ψ_mem, hq.p_mem, hq.K_skew,
      ?_, hq.K_sup, hq.K_holder, hq.ψ_sup, hq.ψ_holder, hq.p_sup⟩
    intro μ x hx
    exact (current_congr_interior (S := S) (W := RetainedSmallField.fineSet S p.X)
      (U := r.W) (U' := W) (μ := μ) (x := x) hG hrep hx).symm.trans (hq.second μ x hx)

/-- The strict argument on the whole segment (`prop:chain-membership`(iii)).
Both configurations are analytic on the bonds. The forms for the second entry
of the argument are analytic. Those for the current of the base exist at
each member, as in `def:evaluation-pairs`. -/
theorem PairData.IsJoined.outerArgumentSegment
    (hp : PairData.IsJoined Q ρ (stepRoots hG S α 𝔅) .strict p) :
    ∃ (P : ℂ → PairData S N) (F : ℂ → BaseForms N S),
    let W := fun z ↦ expMul (aC S) (F z).base p.U
    P Complex.I = p ∧
    (∀ z, (P z).j = p.j ∧ (P z).Ω = p.Ω ∧ (P z).X = p.X ∧ (P z).U = p.U) ∧
    selfRoot hG S p.j p.Ω p.X p.U ∈ criticalRoots hG S α 𝔅 ∧
    IsLayerRegular hG S ρ.Kreg (fun i ↦ ρ.factor .strict p.j i * ρ.reg i) p ∧
    (∀ᶠ x : ℝ in 𝓝 0, (P x).IsReal G ∧ FormsReal (S := S) G p.X (F x) ∧
      ∀ μ, ∀ b ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S p.X) μ,
        W x μ b ∈ G.carrier) ∧
    ∀ y ∈ Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I;
      JoinedToReal G (formedSet Q ρ (stepRoots hG S α 𝔅) .strict) (P z, F z) ∧
      (∀ μ x, AnalyticAt ℂ (fun v ↦ ((P v).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) z) ∧
      (∀ μ x, AnalyticAt ℂ (fun v ↦ (P v).J μ x) z) ∧
      FormsAnalyticAt (S := S) p.X F z ∧
      (∀ μ, ∀ x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S p.X) μ,
        AnalyticAt ℂ (fun v ↦ (W v μ x : Matrix (Fin N) (Fin N) ℂ)) z) ∧
      ExplicitConditions S G Q.βd p.Ω p.j p.X (ρ.factor .strict p.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ
        (P z).Ub (P z).J p.U (F z).A (F z).K (F z).ψ (F z).p ∧
      IsBaseForm G ((1 + Q.βd) / 2) p.Ω p.j p.X
        (fun i ↦ ρ.factor .strict p.j i * ρ.ρ₁ i) (W z) p.U (F z).base ∧
      (∃ V, (V = p.U ∨ 𝔅.holds p.j p.Ω p.X p.U V) ∧
        ∀ μ, ∀ x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S p.X) μ,
          V μ x = W z μ x) ∧
      ∃ K ψ q, ExplicitConditions S G Q.βd p.Ω p.j p.X (ρ.factor .strict p.j)
        ρ.ρ₀ ρ.ρ₁ ρ.CJ (P z).Ub (current (aC S) hG (W z)) p.U (F z).A K ψ q := by
  obtain ⟨F₀, hj⟩ : ∃ F₀, JoinedToReal G (formedSet Q ρ (stepRoots hG S α 𝔅) .strict)
      (p, F₀) := hp
  rcases outerArgumentAt (Q := Q) (ρ := ρ) (α := α) (𝔅 := 𝔅) (p := p) (F := F₀)
    hj.mem with ⟨hroot, hreg, -⟩
  rcases hj with ⟨P, F, hP, -, hfix, ha, hr, hm⟩
  refine ⟨P, F, hP, hfix, hroot, hreg, ?_, ?_⟩
  · filter_upwards [hr] with x hx
    refine ⟨hx.1, hx.2, fun μ b hb ↦ ?_⟩
    exact expMul_apply_mem_carrier (G := G) (A := (F x).base) (U := p.U) (μ := μ)
      (x := b) (SequenceAverages.a0 S) (hx.2.base μ b hb) (hreg.real μ b)
  intro y hy z
  rcases ha y hy with ⟨haU, haJ, haF⟩
  refine ⟨JoinedToReal.segment (S := S) (G := G)
    (𝔓 := formedSet Q ρ (stepRoots hG S α 𝔅) .strict) (p := (p, F₀))
    (Pz := P) (Fz := F) (t := y) hfix ha hr hm hy, haU, haJ, haF, ?_, ?_⟩
  · intro μ x hx
    exact analyticAt_expMul (a := aC S) (A := fun v ↦ (F v).base) (U := fun _ ↦ p.U)
      (ν := μ) (x := x) (e := z) (haF.base μ x hx) analyticAt_const
  · rcases hfix z with ⟨hj, hΩ, hX, hU⟩
    rcases outerArgumentAt (Q := Q) (ρ := ρ) (α := α) (𝔅 := 𝔅) (p := P z) (F := F z)
        (hm y hy) with ⟨-, -, hW⟩
    change (P z).j = p.j at hj
    change (P z).Ω = p.Ω at hΩ
    change (P z).X = p.X at hX
    change (P z).U = p.U at hU
    rw [← hj, ← hΩ, ← hX, ← hU]
    exact ⟨(hm y hy).2, hW⟩

end CoreLean.WilsonLoop

end
