module

public import CoreLean.WilsonLoop.Core.BoundaryMoveFn
public import CoreLean.WilsonLoop.Core.DeepPairs

@[expose] public section

/-!
# Regular terms on the pairs of the constructions

Core (`BALABAN_CORE.tex`), `def:derived-terms`. The terms of the second family are defined at the pairs of the sets
`𝔈°_m(X̂; ρ̄)` only. Their properties are those of `def:regular-terms`, with a smaller set of pairs in the place of the space `𝔘^c_m(X̂; α₀, α₁)`.
`TermsOn Q m 𝔒 E₀ κ` is this structure for a set `𝔒 X` of pairs with gauge fields on every domain `X`.

* `TermsOn`, `RegularTerms.toTermsOn`, `TermsOn.mono`: a family of regular terms is a family over the space, and over every smaller class of pairs.
* `derivedPairs`: the set `𝔓_m(X̂)`, the pairs which are joined to real pairs within `𝔈°_m(X̂; ρ̄)` and which with their gauge field as the real part are representatives of the space.
* `TermsOn.differentiableOn`: a term is a holomorphic function along every holomorphic family of pairs of its set.
* `DeepFormed.move_mem`, `JoinedToReal.move_deep`: the moved pairs over a pair of a coarser scale are pairs of `𝔈°_m(X̂; θρ̄)`, also as joined pairs.

A term is asked to be holomorphic along all the holomorphic families of the pairs of its class. A regular term is holomorphic near the space, which is
more; the `𝐑`-terms, from which the terms of the second family are collected, are holomorphic along the families of their domains only.
-/

open Set Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The pairs of a class of pairs with gauge fields. -/
def pairsOver (𝔒 : ∀ X : Set Torus, Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)) (X : Set Torus) :
    Set (RetainedSmallField.PairOn (N := N) S X) := {q | ∃ U, (q, U) ∈ 𝔒 X}

/-- **A family of terms at scale `m` on the pairs of a class `𝔒`** (`def:derived-terms`). The class consists of the pairs with the gauge fields over
which they are formed; along a family of the pairs of the constructions the gauge field is fixed, and the terms are holomorphic along the families of
pairs over one gauge field. For the pairs of `𝔘^c_m(·; α₀, α₁)` with all gauge fields it is `def:regular-terms`. -/
structure TermsOn {hG : G.LieInput} (Q : PairSetting hG S) (m : ℕ)
    (𝔒 : ∀ X : Set Torus, Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)) (E₀ κ : ℝ) where
  /-- The terms `𝐄'(X̂, ·, z)`. -/
  E : TermFamily (N := N) S
  /-- (i) Holomorphy along the families of pairs of the class over one gauge field. -/
  holo : ∀ X, IsLocDomain S m X → ∀ z ∈ S.TL m ∩ X, ∀ U : SupportedConfig S (fineSet S X) N,
    WilsonLoop.HolomorphicAlongFamilies (pairCoords S) Set.univ ({q | (q, U) ∈ 𝔒 X} ∩ PairManifold S G X) fun q => E X q z
  /-- (ii) Gauge invariance, at two real pairs of the class. For the complex pairs see `TermsOn.gauge_inv_family`. -/
  gauge_inv : ∀ X, IsLocDomain S m X → ∀ z ∈ S.TL m ∩ X, ∀ q ∈ pairsOver 𝔒 X, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) → ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) → gaugePair S w q ∈ pairsOver 𝔒 X →
    E X (gaugePair S w q) z = E X q z
  /-- (iii) The bound. -/
  bound : ∀ X, IsLocDomain S m X → ∀ z ∈ S.TL m ∩ X, ∀ q ∈ pairsOver 𝔒 X, ‖E X q z‖ ≤ E₀ * Real.exp (-κ * linearSize S m X)
  /-- (iv) Covariance of the sum. -/
  sum_covariant : ∀ hm : m ≤ S.k, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry S m)
    (B : LBond (fullSeq S m hm) → Mat), (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
    ∀ U : Cfg, MinimalField (fullSeq S m hm) hG Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
      (∀ X, IsLocDomain S m X → currentPair S hG X U ∈ pairsOver 𝔒 X) →
      (∀ X, IsLocDomain S m X → currentPair S hG X (isometryConfig S r U) ∈ pairsOver 𝔒 X) →
      ∑ᶠ (z : Torus) (_ : z ∈ S.TL m), regularSumAt hG m E (isometryConfig S r U) z =
        ∑ᶠ (z : Torus) (_ : z ∈ S.TL m), regularSumAt hG m E U z
  /-- (v) Covariance of the terms under the translations by vectors of `Ma_m ℤ⁴`: at a pair of the class for which the translate, with the translate of
  the gauge field, is a pair of the class (`FINDINGS.md`, F629). -/
  grid_covariant : ∀ t : Fine, Blocks.InLat S.L (S.mM + m) t → ∀ X, IsLocDomain S m X → SmallLift S X → ∀ z ∈ S.TL m ∩ X, ∀ q U, (q, U) ∈ 𝔒 X →
    (translatePair S t q, translateReal S t U) ∈ 𝔒 _ → E _ (translatePair S t q) (z + S.ef t) = E X q z
  /-- (vi) Covariance of the terms under the permutations of the coordinates, at the real pairs. -/
  perm_covariant : ∀ P : SignedPerm, (∀ μ, P.neg μ = false) → ∀ X, IsLocDomain S m X → ∀ z ∈ S.TL m ∩ X, ∀ q U, (q, U) ∈ 𝔒 X →
    (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) → (permutePair S P q, permuteReal S P U) ∈ 𝔒 _ → E _ (permutePair S P q) (P.applyT z) = E X q z
  /-- The terms do not depend on the second entry at the bonds of `X` which are not interior. -/
  interior_local : ∀ X, IsLocDomain S m X → ∀ z ∈ S.TL m ∩ X, ∀ q ∈ pairsOver 𝔒 X, ∀ q' ∈ pairsOver 𝔒 X, q.1 = q'.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = q'.2 b) → E X q z = E X q' z

variable {hG : G.LieInput} {Q : PairSetting hG S} {m : ℕ} {E₀ κ : ℝ}

/-- A family of regular terms is a family over the space `𝔘^c_m(·; α₀, α₁)`. -/
def _root_.CoreLean.RetainedSmallField.RegularTerms.toTermsOn {α₀ α₁ : ℝ} (T : RegularTerms Q m α₀ α₁ E₀ κ) :
    TermsOn Q m (fun X => {p | p.1 ∈ pairSpace₂ Q m X α₀ α₁}) E₀ κ where
  E := T.E
  holo X hX z hz _ φ _ hφ hD w hw := by
    have hO := φ.isOpen_domain
    have hn := hO.mem_nhds hw
    have hg : DifferentiableAt ℂ (fun w => pairCoords S (φ.toFun w)) w := hφ.differentiableAt hn
    obtain ⟨O', -, hOmem, hF⟩ := T.holo X hX z hz
    obtain ⟨F', hFan, hev⟩ := hF _ (hD hw).2 (hOmem _ (hD hw).1)
    have hEv : (fun w' => T.E X (φ.toFun w') z) =ᶠ[𝓝 w] F' ∘ fun w' => pairCoords S (φ.toFun w') := by
      filter_upwards [hg.continuousAt.tendsto.eventually hev, hn] with w' h1 h2
      exact h1 (φ.toFun w') (hD h2).2 rfl
    exact ((hFan.differentiableAt.comp w hg).congr_of_eventuallyEq hEv).differentiableWithinAt
  gauge_inv X hX z hz q hq _ _ w hw _ := T.gauge_inv X hX z hz q (hq.elim fun _ h => h) w hw
  bound X hX z hz q hq := T.bound X hX z hz q (hq.elim fun _ h => h)
  sum_covariant hm := by
    obtain ⟨ε, hε, h1⟩ := T.sum_covariant hm
    exact ⟨ε, hε, fun r B hB hBn U hU hX hrX => h1 r B hB hBn U hU (fun X hXd => (hX X hXd).elim fun _ h => h)
      fun X hXd => (hrX X hXd).elim fun _ h => h⟩
  grid_covariant t ht X hX hsm z hz q _ hq htq := T.grid_covariant t ht X hX hsm z hz q hq htq
  perm_covariant P hP X hX z hz q _ hq hq1 hq2 hPq := T.perm_covariant P hP X hX z hz q hq hq1 hq2 hPq
  interior_local X hX z hz q hq q' hq' := T.interior_local X hX z hz q (hq.elim fun _ h => h) q' (hq'.elim fun _ h => h)

namespace TermsOn

variable {𝔒 𝔒' : ∀ X : Set (Tor (ellT S.L S.mT)), Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)}

/-- The same terms are a family over every smaller class of pairs. In particular a family of regular terms with the constants `(α₀, α₁, E₀, κ)` is a
family of regular terms on the pairs of the constructions, for all radii (the remark after `def:derived-terms`). -/
def mono (T : TermsOn Q m 𝔒 E₀ κ) (h₀ : ∀ X, 𝔒' X ⊆ 𝔒 X) : TermsOn Q m 𝔒' E₀ κ :=
  have h : ∀ X, pairsOver 𝔒' X ⊆ pairsOver 𝔒 X := fun X _ ⟨U, hq⟩ => ⟨U, h₀ X hq⟩
  { E := T.E
    holo := fun X hX z hz U => (T.holo X hX z hz U).mono (Set.inter_subset_inter_left _ fun _ hq => h₀ X hq)
    gauge_inv := fun X hX z hz q hq h1 h2 w hw hq' => T.gauge_inv X hX z hz q (h X hq) h1 h2 w hw (h X hq')
    bound := fun X hX z hz q hq => T.bound X hX z hz q (h X hq)
    sum_covariant := fun hm => by
      obtain ⟨ε, hε, h1⟩ := T.sum_covariant hm
      exact ⟨ε, hε, fun r B hB hBn U hU hX hrX => h1 r B hB hBn U hU (fun X hXd => h X (hX X hXd)) fun X hXd => h X (hrX X hXd)⟩
    grid_covariant := fun t ht X hX hsm z hz q U hq htq => T.grid_covariant t ht X hX hsm z hz q U (h₀ X hq) (h₀ _ htq)
    perm_covariant := fun P hP X hX z hz q U hq hq1 hq2 hPq => T.perm_covariant P hP X hX z hz q U (h₀ X hq) hq1 hq2 (h₀ _ hPq)
    interior_local := fun X hX z hz q hq q' hq' he hi => T.interior_local X hX z hz q (h X hq) q' (h X hq') he hi }

/-- **A term is holomorphic along the holomorphic families of the pairs of its class** over one gauge field, with parameters in a space of finite
dimension. -/
theorem differentiableOn (T : TermsOn Q m 𝔒 E₀ κ) {X : Set Torus} (hX : IsLocDomain S m X) {z : Torus} (hz : z ∈ S.TL m ∩ X)
    (h𝔒 : pairsOver 𝔒 X ⊆ PairManifold S G X) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {O : Set F} (hO : IsOpen O)
    {f : F → RetainedSmallField.PairOn (N := N) S X} (hf : DifferentiableOn ℂ (fun w => pairCoords S (f w)) O)
    {U : SupportedConfig S (fineSet S X) N} (hmem : ∀ w ∈ O, (f w, U) ∈ 𝔒 X) :
    DifferentiableOn ℂ (fun w => T.E X (f w) z) O := fun w hw =>
  (HolomorphicAlongFamilies.analyticAt_comp (T.holo X hX z hz U) (ψ := f)
    ((hO.eventually_mem hw).mono fun w' hw' => hf.differentiableAt (hO.mem_nhds hw'))
    ((hO.eventually_mem hw).mono fun w' hw' => ⟨hmem w' hw', h𝔒 ⟨U, hmem w' hw'⟩⟩)).differentiableAt.differentiableWithinAt

omit [NeZero N] in
/-- The gauge transformation of a holomorphic family of pairs is a holomorphic family. -/
theorem _root_.CoreLean.RetainedSmallField.gaugePair_differentiableOn {X : Set Torus} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {O : Set F}
    {f : F → RetainedSmallField.PairOn (N := N) S X} (hf : DifferentiableOn ℂ (fun w => pairCoords S (f w)) O) (u : Fine → GLN) :
    DifferentiableOn ℂ (fun w => pairCoords S (gaugePair S u (f w))) O := by
  have h1 : ∀ b, DifferentiableOn ℂ (fun w => ((f w).1 b : Mat)) O := fun b => differentiableOn_pi.1 hf.fst b
  have h2 : ∀ b, DifferentiableOn ℂ (fun w => (f w).2 b) O := fun b => differentiableOn_pi.1 hf.snd b
  refine DifferentiableOn.prodMk (differentiableOn_pi.2 fun b => ?_) (differentiableOn_pi.2 fun b => ?_)
  · have e : ∀ w, ((gaugePair S u (f w)).1 b : Mat) = u b.val.2 * ((f w).1 b : Mat) * ((u (b.val.2 + unit _ b.val.1))⁻¹ : GLN) := fun w => by
      show ((u b.val.2 * supportedConfigValue S (fineSet S X) (f w).1 b.val.1 b.val.2 * (u (b.val.2 + unit _ b.val.1))⁻¹ : GLN) : Mat) = _
      rw [configValue_on S _ b.property]
      rfl
    simp only [e]
    exact ((h1 b).const_mul _).mul_const _
  · have e : ∀ w, (gaugePair S u (f w)).2 b = u b.val.2 * (f w).2 b * ((u b.val.2)⁻¹ : GLN) := fun w => by
      show Ad (u b.val.2) (formValue S X (f w).2 b.val.1 b.val.2) = _
      rw [formValue_on S _ b.property]
      rfl
    simp only [e]
    exact ((h2 b).const_mul _).mul_const _

/-- **The gauge invariance at complex pairs** (`def:derived-terms`(ii), "throughout by continuation" in the proof of `lem:collected-terms`(ii)): along a
holomorphic family of pairs of the class over a connected open set of the complex plane, which is real at the real parameters and whose transform lies in
the class, the term is invariant. A pair of the class on the boundary of the class need not lie in the interior of such a family. -/
theorem gauge_inv_family (T : TermsOn Q m 𝔒 E₀ κ) {X : Set Torus} (hX : IsLocDomain S m X) {z : Torus} (hz : z ∈ S.TL m ∩ X)
    (h𝔒 : pairsOver 𝔒 X ⊆ PairManifold S G X) {O : Set ℂ} (hO : IsOpen O) (hOc : IsPreconnected O) {f : ℂ → RetainedSmallField.PairOn (N := N) S X}
    (hf : DifferentiableOn ℂ (fun w => pairCoords S (f w)) O) {U U' : SupportedConfig S (fineSet S X) N}
    (hmem : ∀ w ∈ O, (f w, U) ∈ 𝔒 X) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (hmem' : ∀ w ∈ O, (gaugePair S u (f w), U') ∈ 𝔒 X) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ O)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ O → (∀ b, (f t).1 b ∈ G.carrier) ∧ ∀ b, (f t).2 b ∈ G.lie) {w : ℂ} (hw : w ∈ O) :
    T.E X (gaugePair S u (f w)) z = T.E X (f w) z := by
  have h1 := (T.differentiableOn hX hz h𝔒 hO (gaugePair_differentiableOn hf u) hmem').analyticOnNhd hO
  have h2 := (T.differentiableOn hX hz h𝔒 hO hf hmem).analyticOnNhd hO
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hOc ht₀ ?_ hw
  have h3 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht h => ht (Complex.ofReal_injective h))
  have h4 : ∀ᶠ t : ℝ in 𝓝[≠] t₀, (t : ℂ) ∈ O :=
    (Complex.continuous_ofReal.continuousAt.eventually_mem (hO.mem_nhds ht₀)).filter_mono nhdsWithin_le_nhds
  exact h3.frequently (h4.mono fun t ht => T.gauge_inv X hX z hz _ ⟨_, hmem _ ht⟩ (hreal t ht).1 (hreal t ht).2 u hu ⟨_, hmem' _ ht⟩).frequently

end TermsOn

/-! ### The pairs of the constructions -/

/-- **The set `𝔓_m(X̂)`** of `def:derived-terms`: the pairs on `X̂` which are joined to real pairs within the sets `𝔈°_m(X̂; ρ̄)`, `X̂` interior for the label, and
which with their gauge field as the real part are representatives of `𝔘^c_m(X̂; α₀, α₁)`. A term depends on the second entry at the interior bonds only
(`def:derived-terms`(i)), so that the second entry of the pair is asked to be that of the construction there. The pairs are given with their gauge
fields.

The join is part of the formation: a pair of the constructions belongs to a holomorphic family with its real point (`lem:real-point`), which is reached by
scaling the data of a minimiser, the field of a move, or the parameters of a chain. -/
def derivedOver (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (m : ℕ) (α₀ α₁ : ℝ) (X : Set Torus) :
    Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N) :=
  {p | ∃ P F, JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} (P, F) ∧ p.1.1 = restrictSupport S (fineSet S X) P.Ub ∧
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → p.1.2 b = P.J b.val.1 b.val.2) ∧
        p.2 = restrictSupport S (fineSet S X) P.U ∧ ∃ A', PairSpaceRep Q m X α₀ α₁ α₀ p.1 p.2 A'}

/-- The pairs of `𝔓_m(X̂)`, without the gauge fields. -/
def derivedPairs (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (m : ℕ) (α₀ α₁ : ℝ) :
    ∀ X : Set Torus, Set (RetainedSmallField.PairOn (N := N) S X) := pairsOver (derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁)

theorem derivedPairs_subset {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {α₀ α₁ : ℝ} (X : Set Torus) :
    derivedPairs Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X ⊆ pairSpace₂ Q m X α₀ α₁ := by
  rintro q ⟨U, P, F, -, -, -, -, A', h⟩
  exact ⟨_, A', h⟩

section Move

variable {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {r : Root S N} {tw : Bool} {P R : PairData S N}

/-- **The moved pairs** (`prop:far-terms-pairs`, the first statement): over a pair of `𝔈°_{n+1}(Y; ρ̄)`, `Y` interior, the pair moved on `X̂ ⊂ Y` by a
field of a scale `m ≤ n` is a pair of `𝔈°_m(X̂; θρ̄)`, and `X̂` is interior. -/
theorem DeepFormed.move_mem (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (h : DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw P R) (hP : P.IsExplicit Q (ρ.const r₀ r₁ c) .large) (hint : P.IsInterior) (hsep : P.IsSeparated)
    (hk : P.j ≤ S.k) (hm : m < P.j) {X : Set Torus} (hX : X ⊆ P.X) {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)}
    (hA : IsMoveField Q m X P.U (c * r₀) A ψ') :
    DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false (P.move hG m P.Ω X A ψ') (R.restrict m P.Ω X) ∧
      (P.move hG m P.Ω X A ψ').IsExplicit Q (ρ.const r₀ r₁ c) .strict ∧ (P.move hG m P.Ω X A ψ').IsInterior := by
  obtain ⟨h0, ha⟩ := h.label
  -- the pair at the scale `m + 1` on a set which contains `X`
  obtain ⟨P₁, R₁, tw₁, h1, h1E, h1I, h1j, h1Ω, h1X, h1U, h1m, h1R⟩ : ∃ (P₁ R₁ : PairData S N) (tw₁ : Bool),
      DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw₁ P₁ R₁ ∧ P₁.IsExplicit Q (ρ.const r₀ r₁ c) .large ∧ P₁.IsInterior ∧ P₁.j = m + 1 ∧ P₁.Ω = P.Ω ∧
        X ⊆ P₁.X ∧ P₁.U = P.U ∧ P₁.move hG m P.Ω X A ψ' = P.move hG m P.Ω X A ψ' ∧ R₁.restrict m P.Ω X = R.restrict m P.Ω X := by
    rcases Nat.lt_or_ge (m + 1) P.j with hlt | hge
    · obtain ⟨h2, h3, h4⟩ := h.restrict_const hL hρ hP hint hX hlt
      exact ⟨_, _, _, h2, h3.mono hρ (Or.inr rfl) h0 fun i hi => ha i (hi.trans hlt), h4, rfl, rfl, subset_rfl, rfl, rfl, rfl⟩
    · exact ⟨P, R, tw, h, hP, hint, by omega, rfl, hX, rfl, rfl, rfl⟩
  have h1sep : P₁.IsSeparated := ⟨by rw [h1Ω]; exact h0, fun i hi => by rw [h1Ω]; exact hsep.sep i (by omega)⟩
  have hb : IsBelow P₁ m P.Ω X := ⟨by omega, h0, fun i hi => ha i (hi.trans hm), fun i _ => by rw [h1Ω], h1X⟩
  have hL1 : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hr₀ : 0 ≤ r₀ := hρ.ρ₀_nonneg 0
  have hle : sp S.L S.k m ≤ sp S.L S.k (m + 1) := by
    have h2 := Lattices.sp_pos (k := S.k) S.Lpos m
    have h3 : sp S.L S.k (m + 1) = S.L * sp S.L S.k m := by simp only [sp, pow_succ]; ring
    rw [h3]
    exact le_mul_of_one_le_left h2.le (by linarith only [hL1])
  have hI : ∀ x ∈ X, ∀ z, dist x z ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k (m + 1)) → z ∈ P.Ω (m + 1) := fun x hx z hz => by
    have h2 := h1I x (h1X hx) z (by rwa [h1j])
    rwa [h1Ω, h1j] at h2
  -- the gauges at the scale `m` with the number `θ`
  have hE2 : LayerGauges S G Q.Br P.Ω m X (fun i => (ρ.const r₀ r₁ c).θ * (ρ.const r₀ r₁ c).ρ₀ i) P₁.U := by
    have h2 := h1E.1.box_top
    rw [h1j, h1Ω] at h2
    refine LayerGauges.deep hL (zero_le_one.trans Q.one_le_Br) (Nat.lt_succ_self m) (fun i hi => ha i (by omega)) h1X hI (r₀ := 1 * r₀)
      (by linarith only [hr₀]) (mul_nonneg (by linarith only [hρ.half_le]) hr₀) ?_ h2
    rw [show m + 1 - m = 1 by omega, pow_one, one_mul, div_le_iff₀ (by linarith only [hL1])]
    have h4 := mul_le_mul hρ.half_le hL1 (by norm_num) (by linarith only [hρ.half_le])
    show r₀ ≤ ρ.θ * r₀ * S.L
    have h5 := mul_le_mul_of_nonneg_right h4 hr₀
    have h6 : (ρ.const r₀ r₁ c).θ * (S.L : ℝ) * r₀ = ρ.θ * r₀ * S.L := by show ρ.θ * (S.L : ℝ) * r₀ = _; ring
    linarith only [h5, h6, hr₀]
  have hA₁ : IsMoveField Q m X P₁.U ((ρ.const r₀ r₁ c).ρ₂ m) A ψ' := by rw [h1U]; exact hA
  have h2 := (evalPair_move (𝓡 := {P₁}) hComplex Q hL hM hρ ⟨.root rfl, h1E⟩ h1sep (by omega) h1j le_rfl hb.zero hb.seq hb.set hE2 hA₁).explicit
  refine ⟨?_, h1m ▸ h2, fun x hx z hz => ?_⟩
  · rw [← h1m, ← h1R]
    exact .moved h1 h1E h1I h1j le_rfl hb hA₁
  · refine ha m hm (hI x hx z (hz.trans ?_))
    show 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k m) ≤ _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)

/-- **The moved pairs over a joined pair** (`prop:far-terms-pairs`, the first statement): over a pair which is joined within `𝔈°_{m'}(Y; ρ̄)`, `Y` interior, the pair
moved on `X̂ ⊂ Y` by a field of a scale `m < m'` is joined within `𝔈°_m(X̂; ρ̄)`. -/
theorem JoinedToReal.move_deep (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) {m' : ℕ}
    (hk : m' ≤ S.k) {X Y : Set Torus} {p : PairData S N × BaseForms N S} (h : JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m' Y p} p)
    (hm : m < m') (hX : X ⊆ Y) {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q m X p.1.U (c * r₀) A ψ') :
    JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} (p.1.move hG m p.1.Ω X A ψ', p.2.move hG p.1.Ub p.1.U A ψ') := by
  have hCJ : 0 ≤ (ρ.const r₀ r₁ c).CJ := by linarith only [hρ.one_le_CJ]
  refine h.move_explicit (Q := Q) (ρ := ρ.const r₀ r₁ c) (n := m) hρ h.mem.separated.zero (fun p' hp' => ⟨_, fun i => layerFactorPlus_le_one
    (by linarith only [hρ.half_le]) hρ.lt_one.le hρ.β_nonneg (by linarith only [hρ.β_le]) _ i, hp'.forms⟩) (by rw [h.mem.set]; exact hX) hA
    fun p' hp' _ e2 _ e4 B φ hB => ?_
  obtain ⟨r, tw, R, hF, hBf⟩ := hp'.formed
  have hm' : m < p'.1.j := by rw [hp'.scale]; exact hm
  have hX' : X ⊆ p'.1.X := by rw [hp'.set]; exact hX
  rw [← e4] at hB
  rw [← e2]
  obtain ⟨h1, h2, h3⟩ := hF.move_mem hComplex hL hM hρ hp'.explicit hp'.interior hp'.separated (by rw [hp'.scale]; exact hk) hm' hX' hB
  -- the conditions for the forms at the scale `m + 1`
  have hq : ExplicitConditions S G Q.βd p'.1.Ω (m + 1) p'.1.X ((ρ.const r₀ r₁ c).factor .large (m + 1)) (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁
      (ρ.const r₀ r₁ c).CJ p'.1.Ub p'.1.J p'.1.U p'.2.A p'.2.K p'.2.ψ p'.2.p := by
    rcases Nat.lt_or_ge (m + 1) p'.1.j with hlt | hge
    · exact (hp'.forms.deep_interior (ρ := ρ.const r₀ r₁ c) (D := 1) (j₀ := 0) Q.βd_pos.le hρ (isDeepRadii_const hL hρ) hF.label.1 hF.label.2 hp'.interior subset_rfl
        (Nat.zero_le _) hlt).mono Q.βd_pos.le hF.label.1 (fun i hi => hF.label.2 i (hi.trans hlt)) (fun i _ => hρ.le_large .strict (m + 1) i) hρ.ρ₀_nonneg
        hρ.ρ₁_nonneg hCJ
    · have e : p'.1.j = m + 1 := by omega
      have h4 := hp'.forms
      rwa [e] at h4
  have h5 := explicitConditions_step hG hComplex Q hL hM (hm.le.trans hk) le_rfl (ΩX := p'.1.Ω) hF.label.1 hF.label.1
    (fun i hi => hp'.separated.sep i (hi.trans hm')) (fun _ _ => subset_rfl) hX' hρ.half_le hρ.lt_one.le hρ.β_nonneg hρ.β_le hρ.ρ₀_nonneg hρ.ρ₁_nonneg
    hρ.growth₀ hρ.growth₁ le_rfl hρ.one_le_CJ hρ.one_le_Cα hρ.c_nonneg hρ.ρ₀_le (hρ.step.trans_eq (sub_zero _).symm) hρ.small hq hB.form_mem hB.form
    hB.fun_mem hB.fun_sup hB.fun_holder
  simp only [zero_mul, sub_zero] at h5
  exact ⟨⟨r, false, _, h1, (hBf.lower (p' := (p'.1.move hG m p'.1.Ω X B φ, p'.2.move hG p'.1.Ub p'.1.U B φ)) Q.βd_pos.le hL hρ hF.label.1 hF.label.2 hm' (fun _ _ => subset_rfl) hX' rfl rfl rfl).large Q.βd_pos.le hρ h1.label.1 h1.label.2⟩, (h2.mono hρ (.inr rfl) h1.label.1 h1.label.2).1, h5.mono Q.βd_pos.le h1.label.1 h1.label.2
    (fun i _ => hρ.le_large .strict m i) hρ.ρ₀_nonneg hρ.ρ₁_nonneg hCJ, h3, ⟨hp'.separated.zero, fun i hi => hp'.separated.sep i (hi.trans hm')⟩, rfl, rfl⟩

end Move

end CoreLean.WilsonLoop

end
