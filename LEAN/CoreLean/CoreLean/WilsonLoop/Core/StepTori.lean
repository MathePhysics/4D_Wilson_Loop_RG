module

public import CoreLean.WilsonLoop.Core.StepDensityTheorem
public import CoreLean.WilsonLoop.Core.TorusFamilies
public import CoreLean.WilsonLoop.Core.TorusRTerms

@[expose] public section

/-!
# The theorem on the step on all tori

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii): the terms `𝐑^{(n+1)}(X, ·)` do not depend on the torus if the coefficients of the steps up to the order `n + 1` do not; with it the regular terms of
both kinds (`thm:small-field-step`(ii), `thm:collected-step`(ii)). One system of parameters is given on all tori of the sides `2L^m`, `m ≥ m_𝕋`. A step carries densities on these tori whose families
agree on the small domains to densities whose families agree on the small domains.

* `TorusStep.E_agrees`, `TorusStep.Ec_agrees`, `TorusStep.Rn_agrees`: the new families of two tori agree.
* `step_density_tori`: **the theorem on the step on all tori**.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace TorusStep

variable {m m' : ℕ} {h : C.mT ≤ m} {h' : C.mT ≤ m'} {Φ : StepFrame (C.onTorus m h) G} {Φ' : StepFrame (C.onTorus m' h') G} {𝒲 : StepWorld Φ} {𝒲' : StepWorld Φ'} {n : ℕ} {hk : n < C.k}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m h).pi j hj)} {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m' h').pi j hj)} {D : DensityCouplings N (C.onTorus m h)}
  {D' : DensityCouplings N (C.onTorus m' h')} (𝒯 : TorusStep (C := C.onTorus m h) 𝒲 hk Rf D) (𝒯' : TorusStep (C := C.onTorus m' h') 𝒲' hk Rf' D')

/-- The conditions of the comparison of the two steps, for a shift of a domain. -/
theorem isShift (hc : 𝒲'.consts = 𝒲.consts) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily (C := C.onTorus m h) hj (Rf j hj)) (ha : Φ.FamiliesAgree Φ' n Rf Rf' D D')
    {F : Finset ((C.onTorus m h).pi (n + 1) hk).Idx} {F' : Finset ((C.onTorus m' h').pi (n + 1) hk).Idx} (hF : F ∈ Cubes.domains ((C.onTorus m h).pi (n + 1) hk).num)
    (hF' : F' ∈ Cubes.domains ((C.onTorus m' h').pi (n + 1) hk).num)
    (τ : LocalShift (C.onTorus m h).size (C.onTorus m' h').size ((C.onTorus m h).r (n + 1) hk).side (((C.onTorus m h).pi (n + 1) hk).unionSites F))
    (hτ : (((C.onTorus m h).pi (n + 1) hk).unionSites F).image τ.map = ((C.onTorus m' h').pi (n + 1) hk).unionSites F') :
    IsShift (C₁ := C.onTorus m h) (C₂ := C.onTorus m' h') 𝒯 𝒯' F F' τ where
  same := ⟨rfl, rfl, rfl, rfl⟩
  consts := hc
  mem := hF
  mem' := hF'
  image := hτ
  rFamily := hRf
  β := ha.β
  βc := ha.βc
  rTerm j hj _ := ha.rTerm j hj
  regular j hj _ := ha.regular j hj
  regularC j hj _ := ha.regularC j hj

/-- **The new regular terms on two tori** (`thm:small-field-step`(ii)). -/
theorem E_agrees (hc : 𝒲'.consts = 𝒲.consts) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily (C := C.onTorus m h) hj (Rf j hj)) (ha : Φ.FamiliesAgree Φ' n Rf Rf' D D') :
    𝒯.E.Agrees 𝒯'.E (Φ.Sp.regularPairs Φ.c (n + 1) hk) (Φ'.Sp.regularPairs Φ'.c (n + 1) hk) (C.r (n + 1) hk).side :=
  fun _ hF _ hF' τ hτ _ hq _ _ hqq z z' _ _ => (𝒯.isShift 𝒯' hc hRf ha hF hF' τ hτ).E_eq (C₁ := C.onTorus m h) (C₂ := C.onTorus m' h') hq hqq z z'

/-- **The new terms of the second family on two tori** (`thm:collected-step`(ii)). -/
theorem Ec_agrees (hc : 𝒲'.consts = 𝒲.consts) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily (C := C.onTorus m h) hj (Rf j hj)) (ha : Φ.FamiliesAgree Φ' n Rf Rf' D D') :
    𝒯.Ec.Agrees 𝒯'.Ec (overPairs (torusOver (C := C.onTorus m h) Φ.D₀ hk (Φ.openOver Rf (n + 1)))) (overPairs (torusOver (C := C.onTorus m' h') Φ'.D₀ hk (Φ'.openOver Rf' (n + 1))))
      (C.r (n + 1) hk).side :=
  fun _ hF _ hF' τ hτ _ hq _ _ hqq z z' _ _ => (𝒯.isShift 𝒯' hc hRf ha hF hF' τ hτ).Ec_eq (C₁ := C.onTorus m h) (C₂ := C.onTorus m' h') hq hqq z z'

/-- **The new `𝐑`-terms on two tori** (`cor:step-r-invariance`(ii)). The domains agree if they are carried in both directions, so the old families are compared in both directions. -/
theorem Rn_agrees (hc : 𝒲'.consts = 𝒲.consts) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily (C := C.onTorus m h) hj (Rf j hj))
    (hRf' : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ'.IsRFamily (C := C.onTorus m' h') hj (Rf' j hj)) (ha : Φ.FamiliesAgree Φ' n Rf Rf' D D') (ha' : Φ'.FamiliesAgree Φ n Rf' Rf D' D) :
    𝒯.Rn.Agrees 𝒯'.Rn (C.r (n + 1) hk).side := by
  have hn : 3 ≤ (C.onTorus m h).size := by
    have h1 := (𝒲.classes.numbers n hk.le).torus
    rw [Φ.D₀.size_eq_N0]
    linarith only [h1, Nat.zero_le (Φ.D₀.toSeqDom.L ^ n)]
  have hn' : 3 ≤ (C.onTorus m' h').size := by
    have h1 := (𝒲'.classes.numbers n hk.le).torus
    rw [Φ'.D₀.size_eq_N0]
    linarith only [h1, Nat.zero_le (Φ'.D₀.toSeqDom.L ^ n)]
  exact RTermFamily.realPart_agrees (G := G) (ρ := (C.onTorus m h).r (n + 1) hk) (ρ' := (C.onTorus m' h').r (n + 1) hk) hn hn' rfl
    (fun X hX X' hX' τ hτ q q' hqq hq => (𝒯.isShift 𝒯' hc hRf ha hX hX' τ hτ).created_shift (C₁ := C.onTorus m h) (C₂ := C.onTorus m' h') hRf' hqq hq)
    fun X' hX' X hX τ hτ q' q hqq hq => ((𝒯'.isShift 𝒯 hc.symm hRf' ha' hX' hX τ hτ).created_shift (C₁ := C.onTorus m' h') (C₂ := C.onTorus m h) hRf hqq hq).1

end TorusStep

namespace StepFrame

variable {m m' : ℕ} {h : C.mT ≤ m} {h' : C.mT ≤ m'} {Φ : StepFrame (C.onTorus m h) G} {Φ' : StepFrame (C.onTorus m' h') G} {n : ℕ}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m h).pi j hj)} {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m' h').pi j hj)} {D : DensityCouplings N (C.onTorus m h)}
  {D' : DensityCouplings N (C.onTorus m' h')}

/-- The agreement does not depend on the domains of the reference sequences. -/
theorem FamiliesAgree.withSeq (ha : Φ.FamiliesAgree Φ' n Rf Rf' D D') {E : DomainSeq (C.onTorus m h).toScales (C.onTorus m h).eM (C.onTorus m h).eM_le_mT Φ.R₁}
    {E' : DomainSeq (C.onTorus m' h').toScales (C.onTorus m' h').eM (C.onTorus m' h').eM_le_mT Φ'.R₁} (hE : Φ.SeqAgree E) (hE' : Φ'.SeqAgree E') :
    (Φ.withSeq E).FamiliesAgree (Φ'.withSeq E') n Rf Rf' D D' where
  β := ha.β
  βc := ha.βc
  rTerm := ha.rTerm
  regular := ha.regular
  regularC j hj h1 h2 := by
    have e : torusOver (C := C.onTorus m h) E hj ((Φ.withSeq E).openOver Rf j) = torusOver Φ.D₀ hj (Φ.openOver Rf j) :=
      congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => torusOver (C := C.onTorus m h) Φ.D₀ hj 𝒪) (openOver_withSeq hE hj)
    have e' : torusOver (C := C.onTorus m' h') E' hj ((Φ'.withSeq E').openOver Rf' j) = torusOver Φ'.D₀ hj (Φ'.openOver Rf' j) :=
      congrArg (fun 𝒪 : RealPairSets Φ'.D₀.toSeqDom N => torusOver (C := C.onTorus m' h') Φ'.D₀ hj 𝒪) (openOver_withSeq hE' hj)
    show (D.Ec j hj).Agrees (D'.Ec j hj) (overPairs (torusOver (C := C.onTorus m h) E hj ((Φ.withSeq E).openOver Rf j)))
      (overPairs (torusOver (C := C.onTorus m' h') E' hj ((Φ'.withSeq E').openOver Rf' j))) _
    rw [e, e']
    exact ha.regularC j hj h1 h2

/-- **The families after the step agree**, if those before it do. -/
theorem FamiliesAgree.step {𝒲 : StepWorld Φ} {𝒲' : StepWorld Φ'} {hk : n < C.k} (ha : Φ.FamiliesAgree Φ' n Rf Rf' D D') (ha' : Φ'.FamiliesAgree Φ n Rf' Rf D' D) (𝒯 : TorusStep (C := C.onTorus m h) 𝒲 hk Rf D)
    (𝒯' : TorusStep (C := C.onTorus m' h') 𝒲' hk Rf' D') (hc : 𝒲'.consts = 𝒲.consts)
    (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily (C := C.onTorus m h) hj (Rf j hj)) (hRf' : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ'.IsRFamily (C := C.onTorus m' h') hj (Rf' j hj))
    (β βc : ℝ) :
    Φ.FamiliesAgree Φ' (n + 1) (newRf (C := C.onTorus m h) Rf (n + 1) hk 𝒯.Rn) (newRf (C := C.onTorus m' h') Rf' (n + 1) hk 𝒯'.Rn) (D.extend n β βc (fun _ => 𝒯.E) fun _ => 𝒯.Ec)
      (D'.extend n β βc (fun _ => 𝒯'.E) fun _ => 𝒯'.Ec) := by
  have hsplit : ∀ {j : ℕ}, j ≤ n + 1 → j ≠ n + 1 ∧ j ≤ n ∨ j = n + 1 := fun h₁ => by omega
  have hR : ∀ {m₁ : ℕ} {h₁ : C.mT ≤ m₁} (R : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m₁ h₁).pi j hj)) (Rn : RTermFamily N ((C.onTorus m₁ h₁).pi (n + 1) hk)) (j) (hj : j ≤ C.k), j ≤ n →
      newRf (C := C.onTorus m₁ h₁) R (n + 1) hk Rn j hj = R j hj := fun {m₁ h₁} R Rn j hj h1 => newRf_of_ne (C := C.onTorus m₁ h₁) R hk Rn hj (by omega)
  refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun j hj h1 h2 => ?_, fun j hj h1 h2 => ?_, fun j hj h1 h2 => ?_⟩
  · obtain ⟨hne, h3⟩ | rfl := hsplit h2
    · rw [DensityCouplings.extend_β_of_ne (C := C.onTorus m h) D β βc _ _ hne, DensityCouplings.extend_β_of_ne (C := C.onTorus m' h') D' β βc _ _ hne]; exact ha.β j h1 h3
    · rw [DensityCouplings.extend_β_self (C := C.onTorus m h) D β βc _ _, DensityCouplings.extend_β_self (C := C.onTorus m' h') D' β βc _ _]
  · obtain ⟨hne, h3⟩ | rfl := hsplit h2
    · rw [DensityCouplings.extend_βc_of_ne (C := C.onTorus m h) D β βc _ _ hne, DensityCouplings.extend_βc_of_ne (C := C.onTorus m' h') D' β βc _ _ hne]; exact ha.βc j h1 h3
    · rw [DensityCouplings.extend_βc_self (C := C.onTorus m h) D β βc _ _, DensityCouplings.extend_βc_self (C := C.onTorus m' h') D' β βc _ _]
  · obtain ⟨hne, h3⟩ | rfl := hsplit h2
    · rw [hR Rf 𝒯.Rn j hj h3, hR Rf' 𝒯'.Rn j hj h3]; exact ha.rTerm j hj h1 h3
    · rw [newRf_self (C := C.onTorus m h) Rf hk 𝒯.Rn, newRf_self (C := C.onTorus m' h') Rf' hk 𝒯'.Rn]; exact 𝒯.Rn_agrees 𝒯' hc hRf hRf' ha ha'
  · obtain ⟨hne, h3⟩ | rfl := hsplit h2
    · rw [DensityCouplings.extend_E_of_ne (C := C.onTorus m h) D β βc _ _ hne hj, DensityCouplings.extend_E_of_ne (C := C.onTorus m' h') D' β βc _ _ hne hj]; exact ha.regular j hj h1 h3
    · rw [DensityCouplings.extend_E_self (C := C.onTorus m h) D β βc _ _ hj, DensityCouplings.extend_E_self (C := C.onTorus m' h') D' β βc _ _ hj]; exact 𝒯.E_agrees 𝒯' hc hRf ha
  · rw [𝒲.classes.openOver_congr (C := C.onTorus m h) hk (hR Rf 𝒯.Rn) h2, 𝒲'.classes.openOver_congr (C := C.onTorus m' h') hk (hR Rf' 𝒯'.Rn) h2]
    obtain ⟨hne, h3⟩ | rfl := hsplit h2
    · rw [DensityCouplings.extend_Ec_of_ne (C := C.onTorus m h) D β βc _ _ hne hj, DensityCouplings.extend_Ec_of_ne (C := C.onTorus m' h') D' β βc _ _ hne hj]; exact ha.regularC j hj h1 h3
    · rw [DensityCouplings.extend_Ec_self (C := C.onTorus m h) D β βc _ _ hj, DensityCouplings.extend_Ec_self (C := C.onTorus m' h') D' β βc _ _ hj]; exact 𝒯.Ec_agrees 𝒯' hc hRf ha

end StepFrame

/-- **`thm:step-density` on all tori**: for constants chosen in the order of the core and small `γ`, one system of parameters is given on all tori of the sides `2L^m`, `m ≥ m_𝕋`. The density `ϱ₀` lies in
the class on every torus; a step carries densities of the class to densities of the class; and if the families of the densities on two tori agree on the small domains, in both directions, so do the new
families, if the coefficients of the step are the same numbers. The numbers `op` of the operations
and the smallness `s₀` of the boxes, which the histories read (`def:history` (iii)(c)), are fixed
before the step (`def:admissible`): the frame carries the given ones. The constants of the minimiser
are known before `κ`, and so before `γ`, and have any given property `Q` which holds for all of them
beyond some thresholds (Core, the proof of `thm:minimiser`, "Constants"). -/
theorem step_density_tori (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) (hLo : Odd L)
    {Q : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r L → Prop} (hQ : ∀ (r : ℝ) (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, Q r hr K) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ), Kₘ.IsMinimalOrbit hr hG ∧ Q r hr Kₘ ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ (e₂ : ℕ) (cA : ℝ), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ → ∀ b : ℝ, 0 ≤ b →
    ∃ E₀c cθ ch γ₅ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 →
    ∀ ℓr : ∀ m, C.mT ≤ m → ℝ, (∀ m h, (C.M : ℝ) ≤ ℓr m h ∧ ℓr m h ≤ Lattices.ellT C.L m) → ∀ 𝓕 : ∀ m h, RelicClasses N (C.onTorus m h),
    ∀ (op : ℕ → ROperationParams) (s₀ : ℝ) (nb : BaseNumbers),
    ∃ Φ : ∀ m (h : C.mT ≤ m), StepFrame (C.onTorus m h) G, (∀ m h, (Φ m h).IsFor s κ κ₀ E₀c cθ ch ∧ (Φ m h).c.HasMinimiser Kₘ eMc ∧ (Φ m h).ℓr = ℓr m h ∧ (Φ m h).Sp.relicFamilies = 𝓕 m h ∧
      (Φ m h).c.op = op ∧ (Φ m h).c.boxSmallness = s₀ ∧ (Φ m h).nb = nb ∧
      (∀ q, (Φ m h).Sp.relicNumber q = relicCount (C.onTorus m h) s.ĝ q.1) ∧
      ∀ Rf, (Φ m h).IsStepDensity Rf (Density.initial (C := C.onTorus m h) (G := G) s.g) ∧ (Φ m h).IsSymmetric Rf (Density.initial (C := C.onTorus m h) (G := G) s.g)) ∧
      ∀ {n : ℕ} (hk : n < C.k), ∃ K : StepConsts G, ∀ (Rf : ∀ m h j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m h).pi j hj)) (ϱ : ∀ m (h : C.mT ≤ m), Density (C.onTorus m h) G n),
        (∀ m h, (Φ m h).IsStepDensity (Rf m h) (ϱ m h)) → (∀ m h, (Φ m h).IsSymmetric (Rf m h) (ϱ m h)) → (∀ j, 1 ≤ j → j ≤ n → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) →
        ∃ (E Ec : ∀ m (h : C.mT ≤ m), (hj : n + 1 ≤ C.k) → RegularFamily N ((C.onTorus m h).pi (n + 1) hj) ((C.onTorus m h).cells (n + 1) hj))
          (Rf' : ∀ m h j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m h).pi j hj)),
          (∀ m h, (Φ m h).IsStepFamilies (C := C.onTorus m h) hk (Rf m h) K (ϱ m h).couplings (E m h) (Ec m h) (Rf' m h)) ∧
          (∀ m h, (Φ m h).HasStepWith (C := C.onTorus m h) hk (Rf m h) (ϱ m h) (E m h) (Ec m h) (Rf' m h)) ∧
          ∀ m h m' h', (Φ m h).FamiliesAgree (Φ m' h') n (Rf m h) (Rf m' h') (ϱ m h).couplings (ϱ m' h').couplings →
            (Φ m' h').FamiliesAgree (Φ m h) n (Rf m' h') (Rf m h) (ϱ m' h').couplings (ϱ m h).couplings → ∀ β βc, (Φ m h).FamiliesAgree (Φ m' h') (n + 1) (Rf' m h) (Rf' m' h') ((ϱ m h).couplings.extend n β βc (E m h) (Ec m h))
              ((ϱ m' h').couplings.extend n β βc (E m' h') (Ec m' h')) := by
  obtain ⟨r, hr, Kₘ, eMc, hKₘ, hQₘ, κ₁, H⟩ := exists_stepWorld_tori G hG hsimple hL hLo (Q := Q) hQ
  refine ⟨r, hr, Kₘ, eMc, hKₘ, hQₘ, κ₁, fun κ κ₀ hκ hκ₀ => ?_⟩
  obtain ⟨e₀, H⟩ := H κ κ₀ hκ hκ₀
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨e₂, cA, hcA, H⟩ := H e he
  refine ⟨e₂, cA, hcA, fun D h1 h2 h3 h4 h5 b hb => ?_⟩
  obtain ⟨E₀c, cθ, ch, γ₅, k1, k2, k3, k4, H⟩ := H D h1 h2 h3 h4 h5 b hb
  refine ⟨E₀c, cθ, ch, min γ₅ (1 / 2), k1, k2, k3, lt_min k4 (by norm_num),
      fun γ hγ hγ₅ C s hs a1 a2 a3 a4 a5 a6 ℓr hℓ 𝓕 op s₀ nb => ?_⟩
  obtain ⟨Φ, hΦ, H𝒲⟩ := H γ hγ (hγ₅.trans (min_le_left _ _)) C s hs a1 a2 a3 a4 a5 a6 ℓr hℓ 𝓕 op s₀ nb
  refine ⟨Φ, fun m h => ⟨(hΦ m h).1, (hΦ m h).2.1, (hΦ m h).2.2.1, (hΦ m h).2.2.2.1,
      (hΦ m h).2.2.2.2.1, (hΦ m h).2.2.2.2.2.1, (hΦ m h).2.2.2.2.2.2.1, (hΦ m h).2.2.2.2.2.2.2, fun Rf => ?_⟩, fun {n} hk => ?_⟩
  · have e1 := (hΦ m h).1.s_eq
    rw [← e1]
    exact ⟨isStepDensity_initial (C := C.onTorus m h) (Φ m h) Rf, isSymmetric_initial (C := C.onTorus m h) (Φ m h) Rf⟩
  obtain ⟨K, H𝒲⟩ := H𝒲 n hk
  refine ⟨K, fun Rf ϱ hϱ hsym hbn => ?_⟩
  -- the threshold of the new scale is positive
  have hε : ∀ m h, 0 < (Φ m h).c.ε (n + 1) := fun m h => by
    have hg := hs.ĝ_pos (n + 1) hk
    have hg1 : s.ĝ (n + 1) < 1 := ((hs.ĝ_le (n + 1) hk).trans (hγ₅.trans (min_le_right _ _))).trans_lt (by norm_num)
    have hl : 0 < logInv (s.ĝ (n + 1)) := Real.log_pos (one_lt_pow₀ ((one_lt_inv₀ hg).2 hg1) two_ne_zero)
    rw [(hΦ m h).1.ε_eq (n + 1) hk, ENNReal.ofReal_pos, hs.ε_eq (n + 1) hk]
    exact mul_pos (mul_pos D.A₀_pos hg) (Real.rpow_pos_of_pos hl _)
  choose hD 𝒲 hK hN using H𝒲
  choose hk₀ h𝒯 using fun m h => (𝒲 m h).exists_torusStep (C := C.onTorus m h) hk rfl ((hϱ m h).withSeq (hD m h))
  let 𝒯 := fun m h => (h𝒯 m h).some
  refine ⟨fun m h _ => (𝒯 m h).E, fun m h _ => (𝒯 m h).Ec, fun m h => newRf (C := C.onTorus m h) (Rf m h) (n + 1) hk (𝒯 m h).Rn, fun m h => ⟨𝒲 m h, hK m h, 𝒯 m h, fun _ => rfl, fun _ => rfl, rfl⟩, fun m h => ?_, fun m h m' h' ha ha' β βc => ?_⟩
  · have hsym' : ((Φ m h).withSeq (.torus (C.onTorus m h).toScales (C.onTorus m h).eM (C.onTorus m h).eM_le_mT (Φ m h).R₁ (n + 1) hk)).IsSymmetric (Rf m h) (ϱ m h) := { hsym m h with }
    have hb' : ∀ j, 1 ≤ j → j ≤ n → |((Φ m h).s.g (j - 1) ^ 2)⁻¹ - ((Φ m h).s.g j ^ 2)⁻¹| ≤ b := by rw [(hΦ m h).1.s_eq]; exact hbn
    exact ((𝒲 m h).hasStep hsym' (hε m h) ((𝒲 m h).stepHolds (hk₀ m h) (𝒯 m h) ((hϱ m h).withSeq (hD m h)) hb' (hsym'.collectedCovariant (𝒲 m h) ((hϱ m h).withSeq (hD m h))) (hN m h))).of_withSeq (hD m h)
  · have h1 := (ha.withSeq (hD m h) (hD m' h')).step (ha'.withSeq (hD m' h') (hD m h)) (𝒯 m h) (𝒯 m' h') ((hK m' h').trans (hK m h).symm) ((hϱ m h).withSeq (hD m h)).rFamilies
      ((hϱ m' h').withSeq (hD m' h')).rFamilies β βc
    exact h1.withSeq (hD m h).symm (hD m' h').symm

end CoreLean.WilsonLoop

end
