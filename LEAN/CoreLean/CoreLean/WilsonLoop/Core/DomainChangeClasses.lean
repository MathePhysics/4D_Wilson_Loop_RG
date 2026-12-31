module

public import CoreLean.WilsonLoop.Core.DomainChange
public import CoreLean.WilsonLoop.Core.CollectedClass
public import CoreLean.WilsonLoop.Core.DerivedDomains

@[expose] public section

/-!
# The classes of pairs under a change of the domains of the reference sequence

Core, `def:pair-space`, `def:derived-terms`: the spaces of pairs, the classes of the pairs of a second family, and the condition that a term is defined at the pairs of the constructions read the
lattice, the grids, and the constants. They are the same for two sequences on one torus.

* `PairSetting.changeDomains`: the pair setting with the same constants.
* `exists_agreeAt`: the spaces of pairs agree for small radii; `mem_orbitOver_changeDomains`: so do the classes over them.
* `RTermFamily.IsDefinedOnJoined.changeDomains`, `EvalFamilyIn.changeDomains`: the conditions on the terms of a density.
-/

open Set Filter Topology Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

variable (R' hR' Ω' h0 h1 h2 h3 h4)

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

/-- The pair setting with the same constants over the sequence with other domains. -/
def PairSetting.changeDomains (Q : PairSetting hG S) : PairSetting hG (S') := { Q with }

variable {R' hR' Ω' h0 h1 h2 h3 h4}

set_option hygiene false in
local notation "chP" => PairData.changeDomains R' hR' Ω' h0 h1 h2 h3 h4
set_option hygiene false in
local notation "chR" => Root.changeDomains R' hR' Ω' h0 h1 h2 h3 h4
set_option hygiene false in
local notation "chF" => BaseForms.changeDomains R' hR' Ω' h0 h1 h2 h3 h4
set_option hygiene false in
local notation "chQ" => PairSetting.changeDomains R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 𝓡₀ : Set (Root S N)} {𝓡' 𝓡₀' : Set (Root (S') N)}

/-- **The spaces of pairs of the scale `j` agree over the two sequences**, for all radii up to `α₀`, `α₁`. -/
def PairsAgreeAt (Q : PairSetting hG S) (R' : ℕ) (hR' : 1 ≤ R') (Ω' : ℕ → Set (Tor (ellT S.L S.mT))) (h0 : Ω' 0 = univ) (h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j)
    (h2 : ∀ j, S.k < j → Ω' j = ∅) (h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c)
    (h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1)))
    (j : ℕ) (α₀ α₁ : ℝ) : Prop :=
  ∀ ⦃a₀ a₁ g : ℝ⦄, 0 ≤ a₀ → 0 < a₁ → a₀ ≤ α₀ → a₁ ≤ α₁ → ∀ (X : Set (Tor (ellT S.L S.mT))) (q : RetainedSmallField.PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N)
    (A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ), PairSpaceRep Q j X a₀ a₁ g q U A' ↔
      PairSpaceRep (S := setDomains S R' hR' Ω' h0 h1 h2 h3 h4) (PairSetting.changeDomains R' hR' Ω' h0 h1 h2 h3 h4 Q) j X a₀ a₁ g q U A'

/-- One of the two implications, from the bounds of the derived configurations. -/
theorem pairSpaceRep_changeDomains {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : RetainedSmallField.PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ} (h : PairSpaceRep Q j X α₀ α₁ γ₀ q U A')
    (hD : DerivedBounds (S') Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ (supportedConfigValue S (fineSet S X) U) (pairConfig S q)) : PairSpaceRep (S := S') (chQ Q) j X α₀ α₁ γ₀ q U A' :=
  { second_mem := h.second_mem
    rep := h.rep
    real_mem := h.real_mem
    real_plaq := h.real_plaq
    real_boxes := h.real_boxes
    form_mem := h.form_mem
    form_sup := h.form_sup
    form_grad := h.form_grad
    plaq_bound := h.plaq_bound
    second_size := IsOfSize.changeDomains h.second_size
    derived := hD }

/-- **The spaces of pairs do not depend on the domains of the sequence** (Core, `def:pair-space`), for small radii. -/
theorem exists_agreeAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
      ∀ R' hR' Ω' h0 h1 h2 h3 h4 {j : ℕ} {α₀ α₁ : ℝ}, j ≤ S.k → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c → PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 j α₀ α₁ := by
  obtain ⟨c, hc, HD⟩ := derivedBounds_domains G hG hGc hconn R₀ P₀ hP₀
  -- one implication, for every sequence
  have key : ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
      ∀ R' hR' Ω' h0 h1 h2 h3 h4 {j : ℕ} {a₀ a₁ g : ℝ}, j ≤ S.k → 0 ≤ a₀ → 0 < a₁ → (S.L : ℝ) ^ 2 * a₀ ≤ c → (S.L : ℝ) * a₁ ≤ c →
        ∀ (X : Set (Tor (ellT S.L S.mT))) (q : RetainedSmallField.PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ),
          PairSpaceRep Q j X a₀ a₁ g q U A' → PairSpaceRep (S := setDomains S R' hR' Ω' h0 h1 h2 h3 h4) (PairSetting.changeDomains R' hR' Ω' h0 h1 h2 h3 h4 Q) j X a₀ a₁ g q U A' := by
    intro S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 j a₀ a₁ g hj ha₀ ha₁ hc₀ hc₁ X q U A' h
    have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
    have hmoveX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → pairConfig S q μ x =
        AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • formValue S X A') μ x := fun μ x hx => by
      show supportedConfigValue S (fineSet S X) q.1 μ x = _
      rw [configValue_on S _ hx, h.rep]
      simp only [AverageHolo.moveC, Pi.smul_apply, configValue_on S U hx]
      rw [formValue_on S _ hx, smul_smul]
    have hUb : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := fun μ x => by
      unfold supportedConfigValue
      split_ifs
      exacts [h.real_mem _, G.carrier.one_mem]
    refine pairSpaceRep_changeDomains h ((HD S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 ha₀ ha₁ hc₀ hc₁ (supportedConfigValue S (fineSet S X) U) (formValue S X A') hUb
      h.real_plaq (fun μ x hx => ⟨by rw [formValue_on S _ hx]; exact h.form_mem _,
        (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
          (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (μ, x)) hx) hsj.le).trans h.form_sup⟩)
      (h.derived.anti_congr subset_rfl (fun _ _ _ => rfl) hmoveX)).anti_congr (S := setDomains S R' hR' Ω' h0 h1 h2 h3 h4) subset_rfl (fun _ _ _ => rfl) fun μ x hx => (hmoveX μ x hx).symm)
  refine ⟨c, hc, fun S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 j α₀ α₁ hj hc₀ hc₁ a₀ a₁ g ha₀ ha₁ h01 h11 X q U A' => ?_⟩
  have e0 := (mul_le_mul_of_nonneg_left h01 (sq_nonneg (S.L : ℝ))).trans hc₀
  have e1 := (mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg S.L)).trans hc₁
  exact ⟨key S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 hj ha₀ ha₁ e0 e1 X q U A',
    key (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) (PairSetting.changeDomains R' hR' Ω' h0 h1 h2 h3 h4 Q) hSL hSame hϱ hM S.R S.one_le_R S.Ω S.Ω_zero S.Ω_succ S.Ω_top S.cubes S.sep hj ha₀ ha₁ e0 e1 X q U A'⟩

/-- **The formations of the deep pairs over two sequences correspond.** -/
theorem DeepFormed.changeDomains {r₀ r₁ c : ℝ} (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') (h𝓡₀ : ∀ r ∈ 𝓡₀, chR r ∈ 𝓡₀') {r : Root S N} {tw : Bool} {P R : PairData S N}
    (h : DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw P R) : DeepFormed (chQ Q) ρ r₀ r₁ c 𝓡' 𝓡₀' (chR r) tw (chP P) (chP R) := by
  induction h with
  | root hr hb => exact .root (h𝓡₀ _ hr) hb.changeDomains
  | third hf hb => exact .third (hf.changeDomains rfl rfl h𝓡) hb.changeDomains
  | moved _ he hi hj hjn hb hA ih => exact .moved ih (he.changeDomains rfl rfl) hi hj hjn hb.changeDomains (hA.changeDomains rfl)
  | free hr hb he hi hb' hf => exact .free (h𝓡₀ _ hr) hb.changeDomains (he.changeDomains rfl rfl) hi hb'.changeDomains (hf.changeDomains rfl)
  | movedThird hf hi hb hA => exact .movedThird (hf.changeDomains rfl rfl h𝓡) hi hb.changeDomains (hA.changeDomains rfl)

theorem IsDeepPair.changeDomains {r₀ r₁ c : ℝ} (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') (h𝓡₀ : ∀ r ∈ 𝓡₀, chR r ∈ 𝓡₀') {m : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {p : PairData S N × BaseForms N S} (h : IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p) : IsDeepPair (chQ Q) ρ r₀ r₁ c 𝓡' 𝓡₀' m X (chP p.1, chF p.2) := by
  obtain ⟨⟨r, tw, R, hf, hB⟩, hg, he, hi, hs, hj, hX⟩ := h
  exact ⟨⟨_, tw, _, hf.changeDomains h𝓡 h𝓡₀, hB.form.changeDomains, hB.regular.changeDomains⟩, hg.changeDomains, he.changeDomains, hi, ⟨hs.zero, hs.sep⟩, hj, hX⟩

/-- **The class of the pairs of a second family is contained in that over another sequence.** -/
theorem mem_orbitOver_changeDomains {r₀ r₁ c : ℝ} (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') (h𝓡₀ : ∀ r ∈ 𝓡₀, chR r ∈ 𝓡₀') {m : ℕ} {α₀ α₁ : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    {p : RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N} (hα₀ : 0 ≤ α₀) (hα₁ : 0 < α₁)
    (hQ : PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 m α₀ α₁) (h : p ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X) :
    (show RetainedSmallField.PairOn (N := N) (S') X × SupportedConfig (S') (fineSet (S') X) N from p) ∈ orbitOver (chQ Q) ρ r₀ r₁ c 𝓡' 𝓡₀' m α₀ α₁ X := by
  obtain ⟨w, hw, P, F, hF, e1, e2, e3, A', hr⟩ := h
  exact ⟨w, hw, chP P, chF F, hF.changeDomains (𝔓' := {p | IsDeepPair (chQ Q) ρ r₀ r₁ c 𝓡' 𝓡₀' m X p}) fun _ hp => IsDeepPair.changeDomains h𝓡 h𝓡₀ hp, e1, e2, e3, A', (hQ hα₀ hα₁ le_rfl le_rfl X _ _ A').1 hr⟩

/-- **A family which is defined at the joined pairs over one sequence is defined at those over another.** -/
theorem RTermFamily.IsDefinedOnJoined.changeDomains {s : PairSize} {j : ℕ} {hj : j ≤ S.k} {R : RTermFamily N (stepGrid S hj)} {r : CubeGrid (SequenceAverages.N0 S)}
    (h𝓡 : ∀ r ∈ 𝓡', Root.changeDomains (S := S') S.R S.one_le_R S.Ω S.Ω_zero S.Ω_succ S.Ω_top S.cubes S.sep r ∈ 𝓡) (h : R.IsDefinedOnJoined (hj := hj) r Q ρ 𝓡 s) :
    RTermFamily.IsDefinedOnJoined (S := S') (hj := hj) R r (chQ Q) ρ 𝓡' s := fun X hX P F hP hi hs hPj hPX =>
  h X hX (P.changeDomains (S := S') S.R S.one_le_R S.Ω S.Ω_zero S.Ω_succ S.Ω_top S.cubes S.sep) _
    (JoinedToReal.changeDomains (S := S') (𝔓 := formedSet (chQ Q) ρ 𝓡' s) (𝔓' := formedSet Q ρ 𝓡 s) (mem_formedSet_changeDomains (S := S') (Q := chQ Q) (Q' := Q) (𝓡 := 𝓡') rfl rfl h𝓡) hP) hi ⟨hs.zero, hs.sep⟩ hPj hPX

theorem BoundaryRead.RealPoint.changeDomains (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {Y : Finset (Site (SequenceAverages.N0 S))} {V : Config N (SequenceAverages.N0 S)}
    {Dom : Set (PairOn N Y × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S)))}
    (h : BoundaryRead.RealPoint Q ρ 𝓡 j Ω X Y V Dom) : BoundaryRead.RealPoint (S := S') (chQ Q) ρ 𝓡' j Ω X Y V Dom := by
  obtain ⟨P, hP, H⟩ := h
  exact ⟨chP P, hP.changeDomains rfl rfl h𝓡, H⟩

/-- **The families of the constructions over two sequences correspond.** -/
theorem EvalFamilyIn.changeDomains (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {Y : Finset (Site (SequenceAverages.N0 S))} {Dom : Set (PairOn N Y × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S)))}
    {φ : PolydiscFamily (PairOn N Y × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S)))}
    (h : EvalFamilyIn Q ρ 𝓡 j Ω X Y Dom φ) : EvalFamilyIn (S := S') (chQ Q) ρ 𝓡' j Ω X Y Dom φ := by
  obtain ⟨u, V, hu, hφ, hr⟩ := h
  refine ⟨u, V, hu, fun s hs => ?_, hr.changeDomains h𝓡⟩
  obtain ⟨P, hP, e1, e2, e3, e4, e5⟩ := hφ s hs
  exact ⟨chP P, hP.changeDomains rfl rfl h𝓡, e1, e2, e3, e4, e5⟩

end CoreLean.WilsonLoop
