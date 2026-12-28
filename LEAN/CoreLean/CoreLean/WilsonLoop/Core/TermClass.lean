module

public import CoreLean.WilsonLoop.Core.PairClass

@[expose] public section

/-!
# Classes of Pairs of a Family of Terms, with Their Arguments

A family of terms on a class of pairs with a gauge field (`TermsOn`) is a family of old terms of the step (`OldFamily`) if the class consists of representatives, is
invariant under the transformations with values in `G`, reads the second entry at the interior bonds only, and contains the moved pairs over its arguments. The
structure `TermClass` collects these conditions.

## Main Statements

* `TermClass`, `TermClass.toTermDomain`, `TermsOn.toOldFamilyOn`.
* `IsPairClass.termClass`: **the representatives in an open class, with the pairs all whose moves lie in the open class as the arguments.**
-/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **A class of pairs with a gauge field at the scale `m`, with its arguments.** -/
structure TermClass (Q : PairSetting hG S) (m : ℕ) (α₀ α₁ : ℝ) where
  /-- The pairs of the class, with their gauge fields. -/
  over : RealPairSets S N
  /-- The arguments, with their gauge fields. -/
  arg : RealPairSets S N
  rep : ∀ X q U, (q, U) ∈ over X → ∃ A', PairSpaceRep Q m X α₀ α₁ α₀ q U A'
  gauge : ∀ X q U, (q, U) ∈ over X → ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) → (gaugePair S w q, supportGauge U w) ∈ over X
  interior : ∀ X q U, (q, U) ∈ over X → ∀ q' : RetainedSmallField.PairOn (N := N) S X, q'.1 = q.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) → (∀ b, q'.2 b ∈ G.lieC) → (q', U) ∈ over X
  arg_gauge : ∀ X q U, (q, U) ∈ arg X → ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) → (gaugePair S w q, supportGauge U w) ∈ arg X
  arg_interior : ∀ X q U, (q, U) ∈ arg X → ∀ q' : RetainedSmallField.PairOn (N := N) S X, q'.1 = q.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) → (q', U) ∈ arg X
  /-- The trivial pair is an argument. -/
  trivial_arg : ∀ X, (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : GLN))), restrictSupport S (fineSet S X) (fun _ _ => 1)) ∈ arg X
  /-- The representatives among the moved pairs over an argument belong to the class. -/
  move_mem : ∀ X, IsLocDomain S m X → ∀ q U, (q, U) ∈ arg X → ∀ (A : Form1 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)),
    IsMoveField Q m X (supportedConfigValue S (fineSet S X) U) (min α₀ α₁) A ψ →
      ∀ A'' : XBonds S X → Mat, PairSpaceRep Q m X α₀ α₁ α₀ (movedPair S hG q A ψ) U A'' → (movedPair S hG q A ψ, U) ∈ over X

variable {Q : PairSetting hG S} {m : ℕ} {α₀ α₁ E₀ κ : ℝ}

/-- The class as the domain of a family of old terms. -/
def TermClass.toTermDomain (𝔠 : TermClass Q m α₀ α₁) : TermDomain Q m α₀ α₁ where
  set X := pairsOver 𝔠.over X
  arg := 𝔠.arg
  set_sub X q hq := hq.elim fun U hU => (𝔠.rep X q U hU).elim fun A' h => ⟨U, A', h⟩
  over := 𝔠.over
  over_set _ _ U h := ⟨U, h⟩
  interior_mem X q hq q' hq' h1 h2 := by
    obtain ⟨V, hV⟩ := hq
    obtain ⟨U, A', h⟩ := id hq'
    exact ⟨V, 𝔠.interior X q V hV q' h1 h2 h.second_mem⟩
  gauge_mem X q hq w hw _ := hq.elim fun U hU => ⟨supportGauge U w, 𝔠.gauge X q U hU w hw⟩
  over_interior X q U hq q' hq' h1 h2 := by
    obtain ⟨V, A', h⟩ := id hq'
    exact 𝔠.interior X q U hq q' h1 h2 h.second_mem
  over_gauge X q U hq w hw _ := 𝔠.gauge X q U hq w hw
  trivial_arg := 𝔠.trivial_arg
  arg_interior := 𝔠.arg_interior
  move_mem X hX q U h _ _ A ψ hA hψ hF hψ1 hψ2 A'' h4 := 𝔠.move_mem X hX q U h A ψ ⟨hA, hψ, hF, hψ1, hψ2⟩ A'' h4

theorem TermClass.over_subset_full (𝔠 : TermClass Q m α₀ α₁) (X : Set Torus) : 𝔠.toTermDomain.over X ⊆ (TermDomain.full Q m α₀ α₁).over X := fun p hp =>
  𝔠.toTermDomain.set_sub X (𝔠.toTermDomain.over_set X p.1 p.2 hp)

/-- **A family of terms on a class is a family of old terms.** -/
def TermsOn.toOldFamilyOn (𝔠 : TermClass Q m α₀ α₁) (T : TermsOn Q m 𝔠.over E₀ κ) : OldFamily Q m α₀ α₁ E₀ κ where
  dom := 𝔠.toTermDomain
  E := T.E
  holo X hX z hz d c' r' f hf U hmem := by
    have e : RetainedSmallField.polydisc c' r' = WilsonLoop.polydisc c' r' := by
      ext w
      simp only [RetainedSmallField.polydisc, WilsonLoop.polydisc, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball, dist_eq_norm]
    rw [e] at hf hmem ⊢
    exact T.holo X hX z hz U ⟨d, c', r', f⟩ (Set.mem_univ _) hf fun w hw => ⟨(hmem w hw).1, (hmem w hw).2⟩
  gauge_inv X hX z hz q hq h1 h2 w hw := T.gauge_inv X hX z hz q hq h1 h2 w hw (hq.elim fun U hU => ⟨supportGauge U w, 𝔠.gauge X q U hU w hw⟩)
  bound := T.bound
  sum_covariant := T.sum_covariant
  grid_covariant := T.grid_covariant
  perm_covariant := T.perm_covariant
  interior_local := T.interior_local

/-- **The representatives in an open class form a class of a family of terms.** Its arguments are the pairs all whose moves lie in the open class. -/
def IsPairClass.termClass {𝒪 : RealPairSets S N} (h𝒪 : IsPairClass G 𝒪) (Q : PairSetting hG S) (hComplex : G.carrier ≤ G.complexified) (hm : m ≤ S.k)
    (hN : 4 * (S.L ^ m + 2) < SequenceAverages.N0 S) (hgr : RepGauge Q m α₀ α₁)
    (htr : ∀ X, (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : GLN))), restrictSupport S (fineSet S X) (fun _ _ => 1)) ∈
      WilsonLoop.moveArgs Q m (min α₀ α₁) 𝒪 X) : TermClass Q m α₀ α₁ where
  over X := {p | p ∈ 𝒪 X ∧ ∃ A', PairSpaceRep Q m X α₀ α₁ α₀ p.1 p.2 A'}
  arg := WilsonLoop.moveArgs Q m (min α₀ α₁) 𝒪
  rep _ _ _ h := h.2
  gauge X q U h w hw := ⟨h𝒪.gauge X q U h.1 w hw, h.2.elim fun A' h2 => hgr X q U A' h2 w hw⟩
  interior X q U h q' h1 h2 h3 := ⟨h𝒪.interior X q U h.1 q' h1 h2, h.2.elim fun A' h4 => ⟨A', h4.congr_interior h1 h2 h3⟩⟩
  arg_gauge := (h𝒪.moveArgs hComplex hm hN).gauge
  arg_interior := (h𝒪.moveArgs hComplex hm hN).interior
  trivial_arg := htr
  move_mem _ _ _ _ h A ψ hA A'' h4 := ⟨h A ψ hA, A'', h4⟩

end CoreLean.WilsonLoop

end
