module

public import CoreLean.WilsonLoop.Core.TermsInSet
public import CoreLean.WilsonLoop.Proof.CellTermSum
public import CoreLean.WilsonLoop.Proof.CouplingTermSum
public import CoreLean.WilsonLoop.Proof.RegularCellDomains
public import CoreLean.WilsonLoop.Proof.RTermSum
public import CoreLean.WilsonLoop.Proof.SecondFamilyFrame

/-!
# The terms of a label which count in a set, at a regular field

Core (`BALABAN_CORE.tex`), `prop:lumped-real` with `prop:lower-scale-chain` and `lem:component-cost`, "The terms of the label": at a real field which is regular inside a set `Y` the sums of
`Core/TermsInSet.lean` are bounded by the numbers `N_i(Y)` of the points of the layers in `Y`.

* `Label.layer_of_mem_innerΛ`, `Label.layer_of_hat_ne_zero`: the layers of the base points of a scale.
* `StepFrame.exists_norm_secondPartIn_le`: the second family.
* `StepFrame.exists_norm_rPartIn_le`: the `𝐑`-terms.
* `CoreTerm.norm_couplingPartIn_le`: the terms of the coupling.
* `CoreTerm.norm_lastPartIn_le`: the first family at the scale `n`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators _root_.CoreLean.RetainedGauge _root_.CoreLean.RetainedVariational PairConcrete RetainedSmallField RetainedUnit WalkFamilies
  _root_.CoreLean.Blocks Cubes CubeGrid Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {P : Type*}

/-- The cube of a site of `Λ_j^{∼-1}` lies in a layer of an index of at least `j`. -/
theorem Label.layer_of_mem_innerΛ {ℓ : Label C n} {j : ℕ} {hj : j ≤ C.k} (hjn : j ≤ n) {x : Site C.size} (hx : x ∈ ℓ.innerΛ j hj) : j ≤ ℓ.cellLayer hj ((C.pi j hj).cubeOf x) := by
  refine not_lt.1 fun hlt => ?_
  have h1 := ℓ.isUnion_Ω j hjn _ (ℓ.Λ_subset_Ω _ (shrinkSites_subset _ _ hx))
  exact Label.centre_notMem_Ω hlt (h1 (centre_mem_sites _))

/-- The cube of a base point whose function `h_z` meets `Λ_j` lies in a layer of an index of at least `j`. -/
theorem Label.layer_of_hat_ne_zero {ℓ : Label C n} {j : ℕ} {hj : j ≤ C.k} (hf : ℓ.Formation) (hR : ∀ i ≤ n, 24 ≤ C.R i) (hjn : j ≤ n) {z : (C.cells j hj).Idx} {x : Site C.size} (hx : x ∈ ℓ.Λ j)
    (hz : (C.cells j hj).hat z x ≠ 0) : j ≤ ℓ.cellLayer hj ((C.pi j hj).cubeOf ((C.cells j hj).centre z)) := by
  refine not_lt.1 fun hlt => ?_
  have h2 := (dinf_lt_of_hat_ne_zero hz).le
  rw [Scales.cells_side] at h2
  have h3 : C.L ^ j ≤ C.M * C.L ^ j := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have h1 := ℓ.isUnion_Ω j hjn _ (hf.mem_Ω_of_dinf_le hR hjn hx (h2.trans (by omega)))
  exact Label.centre_notMem_Ω hlt (h1 (centre_mem_sites _))

/-- **The second family in a set** (Core `prop:lower-scale-chain`, "The second family").
The least block size comes before the numbers `P₀` of the spaces of pairs. -/
theorem StepFrame.exists_norm_secondPartIn_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) (R₀ : SeqDom) (hL : 49 ≤ R₀.L) :
    ∃ m₀ : ℕ, ∀ {P₀ : DerivedConstants hG R₀.L}, P₀.Good → ∀ eM : ℕ, m₀ ≤ eM → ∀ CJ cρ cr : ℝ, 0 < CJ → 0 < cρ → cρ ≤ 1 → 0 < cr → ∃ ᾱ τ B : ℝ, 0 < ᾱ ∧ 0 < τ ∧ 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = R₀.L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.HasClass → Φ.Q₀.P.SameNumbers P₀ → Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM → 27 ≤ Φ.R₁ →
        kappaC + 1 ≤ Φ.c.κ → Φ.ρ.CJ = CJ → Φ.ρ.c = cρ → (∀ i, 0 < Φ.ρ.ρ₀ i) → Monotone Φ.ρ.ρ₀ → ∀ {n : ℕ} (t : CoreTerm C G n), (∀ i ≤ n, Φ.D₀.toSeqDom.Ω i = Set.univ) →
        (∀ i ≤ n, 0 < Φ.ρ.ρ₁ i ∧ Φ.ρ.ρ₁ i ≤ τ ∧ Φ.ρ.ρ₁ i ≤ τ * Φ.c.ᾱ₀ ∧ Φ.ρ.ρ₁ i ≤ Φ.c.ᾱ₁ ∧ Φ.ρ.ρ₀ i ≤ CJ * Φ.c.ᾱ₀ ∧ cr * Φ.s.ĝ i ≤ Φ.ρ.ρ₀ i ∧ 0 < Φ.s.ĝ i ∧ Φ.s.ĝ i ≤ 1 ∧ 0 ≤ Φ.c.Ec i) →
        ∀ (D : DensityCouplings N C), (∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.Ec j hj).IsRegularAlong G (Φ.Sp.derivedOver j hj) (Φ.c.Ec j) Φ.c.κ) →
      ∀ {Y : Finset (Site C.size)} {U : GField G C.size}, t.label.IsRegularInside Φ.c.hG Y ᾱ U →
        (∀ j : Fin n, ∀ X ∈ t.label.domainsIn Y j, (C.pi (j + 1) (t.label.succ_le_k j)).unionSites X ⊆ t.label.Λ (j + 1) →
          PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig ∈ Φ.Sp.derived (j + 1) (t.label.succ_le_k j) X) →
        ‖TermAction.secondPartIn D t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig‖ ≤
          ∑ i : Fin n, (∑ j : Fin n with j ≤ i, B * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.Ec (j + 1))) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  classical
  obtain ⟨m₀, H⟩ := StepFrame.exists_norm_sum_secondFamily_le hG hsimple R₀ hL
  refine ⟨m₀, fun {P₀} hP₀ eM hm CJ cρ cr hCJ hcρ hcρ1 hcr => ?_⟩
  obtain ⟨ᾱ, τ, B, hᾱ, hτ, hB, H⟩ := H hP₀ eM hm CJ cρ cr hCJ hcρ hcρ1 hcr
  refine ⟨ᾱ, τ, B, hᾱ, hτ, hB, ?_⟩
  intro C hCL hCe Φ hcl hP hϱ hM hR₁ hκ hΦJ hΦc h0 hmono n t hΩ hrad D hE Y U hU hmem
  have h1 := H C hCL hCe Φ hcl hP hϱ hM hR₁ hκ hΦJ hΦc h0 hmono t hΩ hrad D hE (Y₀ := Y) hU
    (𝒬 := fun j => ((C.cells (j + 1) (t.label.succ_le_k j)).pointsIn (t.label.innerΛ (j + 1) (t.label.succ_le_k j))).filter fun z => ∃ X ∈ t.label.baseDomains (t.label.succ_le_k j) z, X ∈ t.label.domainsIn Y j)
    (s := fun j z => (t.label.baseDomains (t.label.succ_le_k j) z).filter fun X => X ∈ t.label.domainsIn Y j)
    (fun j z hz => ?_) (fun j hjn z hz y hy => ?_) fun j z hz X hX => ?_
  · refine (le_of_eq (congrArg _ ?_)).trans h1
    unfold TermAction.secondPartIn
    refine sum_congr rfl fun j _ => ?_
    refine ((sum_filter_of_ne fun z hz hne => ?_).symm).trans (sum_congr rfl fun z _ => sum_congr rfl fun X _ => by rw [PairOn.ofCurrent_one])
    obtain ⟨X, hX, -⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact ⟨X, (mem_filter.1 hX).1, (mem_filter.1 hX).2⟩
  · obtain ⟨h2, X, hX, hXY⟩ := mem_filter.1 hz
    refine ⟨Label.layer_of_mem_innerΛ j.2 (mem_pointsIn.1 h2), fun x hx => Label.unionSites_subset_of_mem_domainsIn hXY (mem_unionSites.2 ?_)⟩
    rw [mem_sites.1 hx]
    exact mem_unionSites.1 (mem_pointsIn.1 (mem_filter.1 hX).2.1)
  · obtain ⟨h2, X, hX, hXY⟩ := mem_filter.1 hz
    refine CubeSystem.pow_pred_le_dinf_of_scaleSet (by omega) (Label.mem_domainsIn.1 hXY).2 (mem_unionSites.2 ?_) hy
    rw [cubeOf_centre]
    exact mem_unionSites.1 (mem_pointsIn.1 (mem_filter.1 hX).2.1)
  · obtain ⟨h2, h3⟩ := mem_filter.1 hX
    obtain ⟨h4, h5, h6⟩ := mem_filter.1 h2
    exact ⟨h4, h5, hmem j X h3 h6⟩

/-- **The `𝐑`-terms in a set** (Core `prop:lower-scale-chain`, "The `𝐑`-terms"). -/
theorem StepFrame.exists_norm_rPartIn_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ eM : ℕ, m₀ ≤ eM → ∀ CJ cρ cr : ℝ, 0 < CJ → 0 < cρ → cρ ≤ 1 → 0 < cr → ∃ ᾱ B : ℝ, 0 < ᾱ ∧ 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.HasClass → kappaC + 1 ≤ Φ.c.κ → Φ.ρ.CJ = CJ → Φ.ρ.c = cρ → (∀ i, 0 < Φ.ρ.ρ₀ i) → Monotone Φ.ρ.ρ₀ →
        ∀ {n : ℕ} (t : CoreTerm C G n), (∀ i ≤ n, cr * Φ.s.ĝ i ≤ Φ.ρ.ρ₀ i ∧ 0 < Φ.s.ĝ i ∧ Φ.s.ĝ i ≤ 1) →
        ∀ {P : Type} (T : TermAction N C P), (∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (T.R j hj)) →
      ∀ {Y : Finset (Site C.size)} {U : GField G C.size}, t.label.IsRegularInside Φ.c.hG Y ᾱ U →
        (∀ j : Fin n, ∀ X ∈ T.rDomains t.label j, X ∈ t.label.domainsIn Y j → ∀ V ∈ ({U.toConfig, 1} : Set (Config N C.size)),
          PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ V ∈ (T.R (j + 1) (t.label.succ_le_k j)).domain X) →
        ‖T.rPartIn t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig‖ ≤
          ∑ i : Fin n, (∑ j : Fin n with j ≤ i, B * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1))) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  classical
  obtain ⟨m₀, H⟩ := StepFrame.exists_norm_sum_rFamily_le hG hsimple hL
  refine ⟨m₀, fun eM hm CJ cρ cr hCJ hcρ hcρ1 hcr => ?_⟩
  obtain ⟨ᾱ, B, hᾱ, hB, H⟩ := H eM hm CJ cρ cr hCJ hcρ hcρ1 hcr
  refine ⟨ᾱ, B, hᾱ, hB, ?_⟩
  intro C hCL hCe Φ hcl hκ hΦJ hΦc h0 hmono n t hnum P T hRf Y U hU hmem
  -- a cube of every domain
  have hcube : ∀ (j : Fin n) (X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx), ∃ b, X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num → b ∈ X := fun j X => by
    by_cases h : X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num
    · obtain ⟨b, hb⟩ := (Cubes.mem_domains.1 h).nonempty
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hcube
  refine H C hCL hCe Φ hcl hκ hΦJ hΦc h0 hmono t hnum T.R hRf (Y₀ := Y) hU (s := fun j => (T.rDomains t.label j).filter fun X => X ∈ t.label.domainsIn Y j) (b := b)
    (fun j X hX => ?_) (fun j hjn X hX y hy => ?_) fun j X hX => ?_
  · obtain ⟨h2, h3⟩ := mem_filter.1 hX
    have h4 := (Label.mem_domainsIn.1 h3).1
    have h5 := hb j X h4
    have h6 : (C.pi (j + 1) (t.label.succ_le_k j)).centre (b j X) ∈ (C.pi (j + 1) (t.label.succ_le_k j)).unionSites X := mem_unionSites.2 (by rwa [cubeOf_centre])
    refine ⟨h4, h5, ?_, fun x hx => Label.unionSites_subset_of_mem_domainsIn h3 (mem_unionSites.2 (by rwa [mem_sites.1 hx]))⟩
    have h7 := Label.layer_of_mem_innerΛ (ℓ := t.label) j.2 ((mem_filter.1 h2).2.1 h6)
    rwa [cubeOf_centre] at h7
  · obtain ⟨h2, h3⟩ := mem_filter.1 hX
    obtain ⟨h4, h5⟩ := Label.mem_domainsIn.1 h3
    exact CubeSystem.pow_pred_le_dinf_of_scaleSet (by omega) h5 (mem_unionSites.2 (by rw [cubeOf_centre]; exact hb j X h4)) hy
  · obtain ⟨h2, h3⟩ := mem_filter.1 hX
    exact ⟨hmem j X h2 h3 _ (Or.inl rfl), hmem j X h2 h3 _ (Or.inr rfl)⟩

namespace CoreTerm

variable [CompactSpace G.carrier] (t : CoreTerm C G n)

/-- **The terms of the coupling in a set** (Core `prop:lower-scale-chain`, "The second family"; `def:left-behind`), for coefficients `|β^c_j| ≤ b_j`, `j < n`, and `|β_n + β^c_n| ≤ b_n`. -/
theorem norm_couplingPartIn_le [NeZero N] (hf : t.label.Formation) (hR : ∀ i ≤ n, 24 ≤ C.R i) (hL : 13 ≤ C.L) {hG : G.LieInput} {Y : Finset (Site C.size)} {ᾱ : ℝ} (hᾱ : 0 ≤ ᾱ)
    (hᾱN : Real.sqrt N * ᾱ ≤ 1 / 2) {U : GField G C.size} (hU : t.label.IsRegularInside hG Y ᾱ U) (T : TermAction N C P) (D : DensityCouplings N C)
    (hφ : ∀ j : Fin n, t.label.IsCutoff (j + 1) (t.label.succ_le_k j) (T.cutoff (j + 1))) {b : ℕ → ℝ}
    (hb : ∀ j : Fin n, |if (j : ℕ) + 1 = n then D.β (j + 1) + D.βc (j + 1) else D.βc (j + 1)| ≤ b (j + 1))
    (hlast : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ z, t.label.couplingDomain j z ∈ t.label.domainsIn Y j → ∀ x, T.cutoff (j + 1) x ≠ 0 → (C.cells (j + 1) (t.label.succ_le_k j)).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ‖((plaq U.toConfig μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 / ((C.cells (j + 1) (t.label.succ_le_k j)).side : ℝ) ^ 2) :
    ‖T.couplingPartIn D t.label Y U.toConfig‖ ≤ ∑ i : Fin n, (∑ j : Fin n with j ≤ i, 24 * (C.L : ℝ) ^ 8 * b (j + 1)) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → ℝ, β = fun j : Fin n => if (j : ℕ) + 1 = n then D.β (j + 1) + D.βc (j + 1) else D.βc (j + 1) := ⟨_, rfl⟩
  have hcube : ∀ (j : Fin n) (z : (C.cells (j + 1) (t.label.succ_le_k j)).Idx), (C.cells (j + 1) (t.label.succ_le_k j)).centre z ∈ (C.pi (j + 1) (t.label.succ_le_k j)).unionSites (t.label.couplingDomain j z) :=
    fun j z => mem_unionSites.2 (Label.cubeOf_mem_couplingDomain j z)
  -- the base points whose functions meet `Λ_j`
  obtain ⟨p, hp⟩ : ∃ p : ∀ j : Fin n, (C.cells (j + 1) (t.label.succ_le_k j)).Idx → Prop, ∀ j z, p j z ↔ ∃ x, x ∈ t.label.Λ (j + 1) ∧ (C.cells (j + 1) (t.label.succ_le_k j)).hat z x ≠ 0 :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨𝒬, h𝒬⟩ : ∃ 𝒬 : ∀ j : Fin n, Finset (C.cells (j + 1) (t.label.succ_le_k j)).Idx, ∀ j, 𝒬 j = (univ.filter fun z => t.label.couplingDomain j z ∈ t.label.domainsIn Y j).filter (p j) := ⟨_, fun _ => rfl⟩
  have hz𝒬 : ∀ (j : Fin n), ∀ z ∈ 𝒬 j, t.label.couplingDomain j z ∈ t.label.domainsIn Y j ∧ ∃ x, x ∈ t.label.Λ (j + 1) ∧ (C.cells (j + 1) (t.label.succ_le_k j)).hat z x ≠ 0 := fun j z hz => by
    rw [h𝒬] at hz
    exact ⟨(mem_filter.1 (mem_filter.1 hz).1).2, (hp j z).1 (mem_filter.1 hz).2⟩
  have h1 := t.norm_sum_coupling_le hf hR hL (Y₀ := Y) hᾱ hᾱN hU β (φ := T.cutoff) hφ
    (𝒬 := 𝒬)
    (fun j z hz => ?_) (fun j hjn z hz y hy => ?_) fun j hjn z hz => ?_
  · refine (le_of_eq (congrArg _ ?_)).trans (h1.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)) (Nat.cast_nonneg _)))
    · unfold TermAction.couplingPartIn
      rw [hβ]
      refine sum_congr rfl fun j _ => ?_
      rw [h𝒬 j]
      refine (sum_filter_of_ne fun z _ hne => ?_).symm
      by_contra hno
      refine hne ?_
      have h2 : T.cutoff (j + 1) * (C.cells (j + 1) (t.label.succ_le_k j)).hat z = 0 := by
        funext x
        by_contra hx
        exact hno ((hp j z).2 ⟨x, by_contra fun h => left_ne_zero_of_mul hx ((hφ j).eq_zero x h), right_ne_zero_of_mul hx⟩)
      rw [h2]
      simp [weightedAction, plaquetteAction]
    · rw [hβ]
      exact hb j
  · obtain ⟨h2, x, hx, hx'⟩ := hz𝒬 j z hz
    refine ⟨Label.layer_of_hat_ne_zero hf hR j.2 hx hx', fun x hx => Label.unionSites_subset_of_mem_domainsIn h2 (mem_unionSites.2 ?_)⟩
    rw [mem_sites.1 hx]
    exact Label.cubeOf_mem_couplingDomain j z
  · have h2 := (Label.mem_domainsIn.1 (hz𝒬 j z hz).1).2
    refine ⟨CubeSystem.three_mul_le_dinf_of_scaleSet hjn h2 (hcube j z) hy, fun _ => CubeSystem.pow_pred_le_dinf_of_scaleSet hjn h2 (mem_unionSites.2 ?_) hy⟩
    rw [cubeOf_centre]
    exact Label.cubeOf_mem_couplingDomain j z
  · exact hlast j hjn z (hz𝒬 j z hz).1

omit [CompactSpace G.carrier] in
/-- **The first family at the scale `n` in a set** (Core `lem:component-cost`, "The terms of the label"): the bound by the suprema. -/
theorem norm_lastPartIn_le [NeZero N] (D : DensityCouplings N C) {a : ℝ} {hG : G.LieInput} {Y : Finset (Site C.size)} {U : Config N C.size} {𝔘 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)} {E₀ κ : ℝ}
    (hκ : kappaC ≤ κ) (hE₀ : 0 ≤ E₀) (hE : ∀ j : Fin n, (j : ℕ) + 1 = n → (D.E (j + 1) (t.label.succ_le_k j)).IsRegular G (𝔘 (j + 1) (t.label.succ_le_k j)) E₀ κ)
    (hmem : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ X ∈ t.label.domainsIn Y j, (C.pi (j + 1) (t.label.succ_le_k j)).unionSites X ⊆ t.label.Λ (j + 1) → ∀ V ∈ ({U, 1} : Set (Config N C.size)),
      PairOn.ofCurrent (a : ℂ) hG _ V ∈ 𝔘 (j + 1) (t.label.succ_le_k j) X) :
    ‖TermAction.lastPartIn D t.label (a : ℂ) hG Y U‖ ≤ ∑ i : Fin n, (2 * E₀ * PolymerGrid.D7) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  classical
  have hD7 := PolymerGrid.D7_pos.le
  unfold TermAction.lastPartIn
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))
  have hjn := (mem_filter.1 hj).2
  obtain ⟨𝒬, h𝒬⟩ : ∃ 𝒬, 𝒬 = ((C.cells (j + 1) (t.label.succ_le_k j)).pointsIn (t.label.innerΛ (j + 1) (t.label.succ_le_k j))).filter fun z => ∃ X ∈ t.label.baseDomains (t.label.succ_le_k j) z, X ∈ t.label.domainsIn Y j := ⟨_, rfl⟩
  have h1 : ∑ z ∈ (C.cells (j + 1) (t.label.succ_le_k j)).pointsIn (t.label.innerΛ (j + 1) (t.label.succ_le_k j)), ∑ X ∈ t.label.baseDomains (t.label.succ_le_k j) z with X ∈ t.label.domainsIn Y j,
      (D.E (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (a : ℂ) hG _ U) z - D.E (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (a : ℂ) hG _ 1) z) =
      ∑ z ∈ 𝒬, ∑ X ∈ t.label.baseDomains (t.label.succ_le_k j) z with X ∈ t.label.domainsIn Y j,
        (D.E (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (a : ℂ) hG _ U) z - D.E (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (a : ℂ) hG _ 1) z) := by
    rw [h𝒬]
    refine (sum_filter_of_ne fun z hz hne => ?_).symm
    obtain ⟨X, hX, -⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact ⟨X, (mem_filter.1 hX).1, (mem_filter.1 hX).2⟩
  rw [h1]
  refine (norm_sum_le_of_le _ fun z _ => ?_).trans ((sum_const (2 * E₀ * PolymerGrid.D7)).trans_le ?_)
  · rw [sum_sub_distrib]
    have h2 : ∀ V ∈ ({U, 1} : Set (Config N C.size)), ‖∑ X ∈ t.label.baseDomains (t.label.succ_le_k j) z with X ∈ t.label.domainsIn Y j, D.E (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (a : ℂ) hG _ V) z‖ ≤ E₀ * PolymerGrid.D7 := fun V hV => by
      have h3 := (hE j hjn).norm_sum_baseDomains_le (ℓ := t.label) hκ hE₀ (a := a) (hG := hG) (V := V) (z := z) (s := (t.label.baseDomains (t.label.succ_le_k j) z).filter fun X => X ∈ t.label.domainsIn Y j) (D := 0)
        (fun X hX => hmem j hjn X (mem_filter.1 hX).2 (mem_filter.1 (mem_filter.1 hX).1).2.2 V hV) (filter_subset _ _) fun X _ => linSize_nonneg X
      rwa [mul_zero, neg_zero, Real.exp_zero, mul_one] at h3
    refine (norm_sub_le _ _).trans ((add_le_add (h2 U (Or.inl rfl)) (h2 1 (Or.inr rfl))).trans_eq (by ring))
  · rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (by positivity)
    unfold layerCount
    refine card_le_card fun z hz => ?_
    rw [h𝒬] at hz
    obtain ⟨h2, X, hX, hXY⟩ := mem_filter.1 hz
    have h3 := mem_pointsIn.1 h2
    refine mem_filter.2 ⟨mem_pointsIn.2 (mem_sdiff.2 ⟨t.label.Λ_subset_Ω _ (shrinkSites_subset _ _ h3), ?_⟩), not_disjoint_iff.2 ⟨(C.cells (j + 1) (t.label.succ_le_k j)).centre z, ?_, ?_⟩⟩
    · rw [t.label.Ω_of_lt _ (by omega)]
      exact notMem_empty _
    · rw [unionSites_singleton]
      exact centre_mem_sites z
    · exact Label.unionSites_subset_of_mem_domainsIn hXY (mem_pointsIn.1 (mem_filter.1 hX).2.1)

end CoreTerm

end CoreLean.WilsonLoop

end
