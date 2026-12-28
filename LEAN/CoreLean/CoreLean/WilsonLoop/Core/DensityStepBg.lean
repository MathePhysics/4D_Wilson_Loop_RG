module

public import CoreLean.WilsonLoop.Core.JoinedGood
public import CoreLean.WilsonLoop.Core.StepBgArg
public import CoreLean.WilsonLoop.Core.StepTermZones

@[expose] public section

/-!
# The backgrounds of a step lie in the domain of the new terms

* `IsGoodAt.near_ofBackground`: a condition on the arguments which holds near the joined pairs holds near the arguments of a background, if the background is itself such a pair.
* `HistoryTests.BoundaryChangeStep.isStepArg_ofRegular`: a gauge field which is regular on the support of a new term with its margin is an argument of the step on the zones of the term.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {i : ℕ} {Y W : Finset (Site (SequenceAverages.N0 S))}

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

variable {θ : ℝ} {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {Rb Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {rb : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}

/-- **A condition which holds near the joined pairs holds near a background**: the pair is that of the gauge field `U` with its own current and with trivial forms, the rotation is trivial, and the
boundary field vanishes off the bonds where it is read. -/
theorem IsGoodAt.near_ofBackground (hle : G.carrier ≤ G.complexified) {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)} {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ}
    {ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {P : PairData (S') N} {F : BaseForms N (S')} (h : IsGoodAt Q 𝒟 Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F)
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) (hPb : P.Ub = U) (hPJ : P.J = _root_.CoreLean.current (aC S) hG U) (hPU : P.U = U) (hA : ∀ μ y, F.A μ y = 0)
    (h1 : 1 ∈ ad) (hrb : rb.IsValid i) (harg : IsStepArg hG S Yt Ys Q.βd t₀ (2 * ν₁) γ₀ U 0 0 0 (_root_.CoreLean.current (aC S) hG U)) {f : Fin i → Form1 N (SequenceAverages.N0 S)}
    (hf : IsBoundaryField G rb i Sb f) (hlie : ∀ l μ x, f l μ x ∈ G.lieC) (hoff : ∀ l μ x, (μ, x) ∉ Rb l → f l μ x = 0) :
    ∀ᶠ z in 𝓝 ((RepArgs.ofBackground hG (aC S) U f).coords hG), (RepArgs.ofBackground hG (aC S) U f).ofCoords z ∈ 𝒟 := by
  have e : (fun l μ x => if (μ, x) ∈ Rb l then f l μ x else 0) = f := funext fun l => funext fun μ => funext fun x => by
    by_cases hx : (μ, x) ∈ Rb l
    · exact ite_eq_left hx
    · exact (ite_eq_right hx).trans (hoff l μ x hx).symm
  have k := represents_normal_ofBackground (S := S) (hG := hG) (Y := Y) (W := W) hle hU f Rb
  rw [e] at k
  have e1 : BdArgs.gauge 1 ((pairRestrict Y (P.Ub, P.J), 1, f) : BdArgs N (SequenceAverages.N0 S) i Y) = (PairOn.ofCurrent (aC S) hG Y U, 1, f) := by
    rw [hPb, hPJ]
    exact Prod.ext (PairOn.gauge_one _) (Prod.ext (one_mul _) (funext fun l => funext fun μ => funext fun x => Ad_one _))
  refine h 1 f h1 (fun x _ => ⟨G.complexified.one_mem, fun l hl hl' _ _ => adBound_one (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ?_ (hrb.rotation_mem l hl hl').1.le) (by positivity)))⟩) hf 1
    (fun _ => G.carrier.one_mem) ((one_mul (1 : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)).symm ▸ h1) _ (e1.symm ▸ k) harg (fun _ => G.complexified.one_mem) hlie fun μ y _ => ⟨?_, ?_⟩
  · rcases hrb.margin_eq with e | e <;> rw [e] <;> norm_num
  · rw [hPU]
    exact (by simp [Config.gauge] : U μ y = U.gauge 1 μ y)
  · have e2 : Ad ((1 : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) y) (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [Ad]
    exact ((congrArg (Ad _) (hA μ y)).trans e2).symm

namespace HistoryTests.BoundaryChangeStep

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {T : H.BoundaryChangeStep eM₁ R₂ σ}

/-- **A gauge field which is regular on the support of a new term with its margin is an argument of the step** on the zones of the term, with trivial forms and its own current. -/
theorem isStepArg_ofRegular {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} {τ : ℕ → ℝ} {U : Config N (SequenceAverages.N0 T.seqDom)}
    (hreg : IsRegularIn hG T.seqDom τ (n + 1) T.seqDom.Ω (T.newMargin k X) U) {βd t n' γ₀ : ℝ} (hτ : ∀ l ≤ n + 1, τ l ≤ t) (hn : 0 ≤ n') (hγ : 0 ≤ γ₀) (ht : t ≤ γ₀) :
    IsStepArg hG T.seqDom (T.fieldZone k X) (T.formZone k X) βd t n' γ₀ U 0 0 0 (_root_.CoreLean.current (aC T.seqDom) hG U) := by
  have hr := hreg.mono le_rfl (fun _ _ => subset_rfl) T.fieldZone_subset
  have hl : ∀ x, InLayer T.seqDom T.seqDom.Ω (n + 1) (T.seqDom.toDomSeq.sc x) x := inLayer_sc (S := T.seqDom) (j := n + 1) fun i hi => by
    change C.toScales.toTorus ((ℓ.step σ T.hLR).Ω i) = ∅
    rw [(ℓ.step σ T.hLR).Ω_of_lt i hi]
    simp [Scales.toTorus]
  refine isStepArg_ofBackground T.formZone_subset_fieldZone hn hγ ht (fun μ ν x hμ hx => ?_) fun μ x hx => ?_
  · rw [vectorBlockSpacing_eq_sp]
    exact (hr.plaq _ (hl x).le μ ν x hμ (hl x).mem hx).trans (mul_le_mul_of_nonneg_right (hτ _ (hl x).le) (sq_nonneg _))
  · rw [vectorBlockSpacing_eq_sp]
    exact (hr.current _ (hl x).le μ x (hl x).mem hx).trans (hτ _ (hl x).le)

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop
