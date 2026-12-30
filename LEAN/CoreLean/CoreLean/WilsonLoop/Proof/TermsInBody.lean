module

public import CoreLean.WilsonLoop.Core.BodyLayerSum
public import CoreLean.WilsonLoop.Proof.TermsInSetBound

/-!
# The regular terms and the `𝐑`-terms of a label in the body of a component

Core (`BALABAN_CORE.tex`), `prop:lumped-real` and `lem:component-cost`, "The terms of the label": the regular terms of both families, the terms of the coupling, and the `𝐑`-terms of a label which
count in the body of a component (`TermAction.regularPartIn`, `TermAction.rPartIn`), read at a real configuration which is regular inside the body.

* `StepFrame.ReadsTermsIn`: the conditions on the configuration at which the terms are read.
* `StepFrame.exists_norm_termsIn_le`: the sum is at most `∑_i E (1/(1 - L^{-β'}) + ∑_{l ≤ i} ĝ_l^{-2} (E^c_l + ϱ_l)) N_i(Y)`, the sum over the layers with the weights of `𝖤_n`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators _root_.CoreLean.RetainedGauge _root_.CoreLean.RetainedVariational PairConcrete RetainedSmallField RetainedUnit WalkFamilies
  _root_.CoreLean.Blocks Cubes CubeGrid Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {P : Type*}

/-- A field which is regular inside a set is so with a larger constant. -/
theorem Label.IsRegularInside.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hG : G.LieInput} {Y : Finset (Site C.size)} {α α' : ℝ} {U : GField G C.size} (h : ℓ.IsRegularInside hG Y α U) (hα : α ≤ α') :
    ℓ.IsRegularInside hG Y α' U := fun i hi hin S hS hSY =>
  ⟨fun p hp => ((h i hi hin S hS hSY).1 p hp).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _)),
    fun b hb => ((h i hi hin S hS hSY).2 b hb).trans (div_le_div_of_nonneg_right hα (pow_pos (C.spacing_pos i) 3).le)⟩

/-- **The configuration `U` reads the terms of a label which count in `Y`** (Core `prop:chain-membership`(iii), `prop:lower-scale-chain`): it is regular inside `Y`, and its pairs lie in the spaces of the
terms which count in `Y`; at the scale `n` its plaquettes at the terms of the coupling are at most `½ (a₀/a_n)²`. -/
structure StepFrame.ReadsTermsIn [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} (Φ : StepFrame C G) {n : ℕ} (ℓ : Label C n) (T : TermAction N C P) (Y : Finset (Site C.size)) (α : ℝ) (U : GField G C.size) : Prop where
  regular : ℓ.IsRegularInside Φ.c.hG Y α U
  first : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ X ∈ ℓ.domainsIn Y j, (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1) → ∀ V ∈ ({U.toConfig, 1} : Set (Config N C.size)),
    PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ V ∈ pairSpace Φ.Pd (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀
  second : ∀ j : Fin n, ∀ X ∈ ℓ.domainsIn Y j, (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1) →
    PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig ∈ Φ.Sp.derived (j + 1) (ℓ.succ_le_k j) X
  rTerm : ∀ j : Fin n, ∀ X ∈ T.rDomains ℓ j, X ∈ ℓ.domainsIn Y j → ∀ V ∈ ({U.toConfig, 1} : Set (Config N C.size)), PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ V ∈ (T.R (j + 1) (ℓ.succ_le_k j)).domain X
  coupling : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ z, ℓ.couplingDomain j z ∈ ℓ.domainsIn Y j → ∀ x, T.cutoff (j + 1) x ≠ 0 → (C.cells (j + 1) (ℓ.succ_le_k j)).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
    ‖((plaq U.toConfig μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 / ((C.cells (j + 1) (ℓ.succ_le_k j)).side : ℝ) ^ 2

/-- **The regular terms and the `𝐑`-terms of a label in a set** (Core `prop:lumped-real`, "The terms attached to `Z`"; `lem:component-cost`, "The terms of the label"), at a configuration which reads
them: for coefficients with `|β_n| ≤ C_β E₀` and `|β^c_j| ≤ C_β E^c_j` they are together at most the sum over the layers in the set with the weights of `𝖤_n`. -/
theorem StepFrame.exists_norm_termsIn_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (R₀ : SeqDom) (hL : 49 ≤ R₀.L) {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ → ∃ m₀ : ℕ,
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ R₀.L ^ mc → m₀ ≤ eM →
    ∀ {ᾱ₀ ᾱ₁ κ E₀ : ℝ}, 0 < ᾱ₀ → 0 < ᾱ₁ → polarisationKappa ≤ κ → kappaC + 1 ≤ κ → 0 < E₀ → ∀ K₉ CJ cρ cr Cβ : ℝ, 0 < CJ → 0 < cρ → cρ ≤ 1 → 0 < cr → 0 ≤ Cβ →
    ∃ (ᾱ τ : ℝ) (B : ℝ → ℝ), 0 < ᾱ ∧ 0 < τ ∧ (∀ β', 0 ≤ B β') ∧
      ∀ C : CubeSystem, C.L = R₀.L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.HasClass → Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG → Φ.Pd.HasNumbers P₀ βd Br mc →
        Φ.Q₀.P.SameNumbers P₀ → Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM → 27 ≤ Φ.R₁ → Φ.c.κ = κ → Φ.c.ᾱ₀ = ᾱ₀ → Φ.c.ᾱ₁ = ᾱ₁ → Φ.ρ.CJ = CJ → Φ.ρ.c = cρ →
        (∀ i, 0 < Φ.ρ.ρ₀ i) → Monotone Φ.ρ.ρ₀ → ∀ {n : ℕ} (t : CoreTerm C G n), t.label.Formation → t.label.Separated → (∀ i ≤ n, 24 ≤ C.R i) → (∀ i ≤ n, Φ.D₀.toSeqDom.Ω i = Set.univ) →
        (∀ i ≤ n, 0 < Φ.ρ.ρ₁ i ∧ Φ.ρ.ρ₁ i ≤ τ ∧ Φ.ρ.ρ₁ i ≤ τ * Φ.c.ᾱ₀ ∧ Φ.ρ.ρ₁ i ≤ Φ.c.ᾱ₁ ∧ Φ.ρ.ρ₀ i ≤ CJ * Φ.c.ᾱ₀ ∧ cr * Φ.s.ĝ i ≤ Φ.ρ.ρ₀ i ∧ 0 < Φ.s.ĝ i ∧ Φ.s.ĝ i ≤ 1 ∧ 0 ≤ Φ.c.Ec i) →
      ∀ (T : TermAction N C P) (D : DensityCouplings N C) {ℓr : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        (∀ j : Fin n, (D.E (j + 1) (t.label.succ_le_k j)).IsRegular G (fun X ↦ pairSpace Φ.Pd (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X) ᾱ₀ ᾱ₁ ᾱ₀) E₀ κ ∧
          Φ.c.IsCovariantFamily (t.label.succ_le_k j) (D.E (j + 1) (t.label.succ_le_k j)) ∧ t.label.IsCutoff (j + 1) (t.label.succ_le_k j) (T.cutoff (j + 1)) ∧
          Φ.c.IsRefCoeff K₉ ℓr (t.label.succ_le_k j) (D.E (j + 1) (t.label.succ_le_k j)) E₀ (D.β (j + 1)) ∧ |D.β (j + 1)| ≤ Cβ * E₀ ∧ |D.βc (j + 1)| ≤ Cβ * Φ.c.Ec (j + 1)) →
        (∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.Ec j hj).IsRegularAlong G (Φ.Sp.derivedOver j hj) (Φ.c.Ec j) Φ.c.κ) →
        (∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (T.R j hj)) →
      ∀ {Y : Finset (Site C.size)} {U : GField G C.size}, Φ.ReadsTermsIn t.label T Y ᾱ U → ∀ β' ∈ Set.Ioc 0 βd,
        ‖T.regularPartIn D t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + T.rPartIn t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig‖ ≤
          ∑ i : Fin n, B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l)) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  obtain ⟨Mc, m₁, H₁⟩ := exists_norm_sum_cellTerm_le (P := P) hsimple hL hLh hh
  refine ⟨Mc, fun {P₀} hP₀ hpg => ?_⟩
  obtain ⟨m₂, H₂⟩ := StepFrame.exists_norm_secondPartIn_le G.lieInput_of_compactSpace hsimple R₀ hL hP₀
  obtain ⟨m₃, H₃⟩ := StepFrame.exists_norm_rPartIn_le (P := P) G.lieInput_of_compactSpace hsimple hL
  refine ⟨max m₁ (max m₂ m₃), fun {βd} hd Br mc eM hMc hm {ᾱ₀ ᾱ₁ κ E₀} hᾱ₀ hᾱ₁ hκ hκ1 hE₀ K₉ CJ cρ cr Cβ hCJ hcρ hcρ1 hcr hCβ => ?_⟩
  obtain ⟨hm1, hm2, hm3⟩ : m₁ ≤ eM ∧ m₂ ≤ eM ∧ m₃ ≤ eM := ⟨(le_max_left _ _).trans hm, ((le_max_left _ _).trans (le_max_right _ _)).trans hm, ((le_max_right _ _).trans (le_max_right _ _)).trans hm⟩
  obtain ⟨α₁, B₁, hα₁, hB₁, H₁⟩ := H₁ hP₀ hpg hd Br mc eM hMc hm1 hᾱ₀ hᾱ₁ hκ hE₀ K₉
  obtain ⟨α₂, τ, B₂, hα₂, hτ, hB₂, H₂⟩ := H₂ eM hm2 CJ cρ cr hCJ hcρ hcρ1 hcr
  obtain ⟨α₃, B₃, hα₃, hB₃, H₃⟩ := H₃ eM hm3 CJ cρ cr hCJ hcρ hcρ1 hcr
  have hN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hN1 : 0 < 2 * (Real.sqrt N + 1) := by positivity
  have hD7 := PolymerGrid.D7_pos.le
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 24 * (R₀.L : ℝ) ^ 8 * Cβ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨min (min α₁ α₂) (min α₃ (1 / (2 * (Real.sqrt N + 1)))), τ, fun β' => 2 * B₁ β' + 2 * E₀ * PolymerGrid.D7 + B₂ + B₃ + Q * E₀ + Q, lt_min (lt_min hα₁ hα₂) (lt_min hα₃ (by positivity)), hτ,
    fun β' => by have := hB₁ β'; positivity, ?_⟩
  intro C hCL hCe Φ hcl hmin hPn hP hϱ hM hR₁ hΦκ hΦ₀ hΦ₁ hΦJ hΦc h0 hmono n t hf hs hR hΩ hrad T D ℓr hℓr hℓs hfam hEc hRf Y U hU β' hβ'
  have hL0 : (1 : ℝ) < C.L := by exact_mod_cast (by omega : 1 < C.L)
  -- the parts
  have hU₁ := hU.regular.mono (min_le_left (min α₁ α₂) (min α₃ (1 / (2 * (Real.sqrt N + 1)))))
  have hU₂ := hU.regular.mono (min_le_right (min α₁ α₂) (min α₃ (1 / (2 * (Real.sqrt N + 1)))))
  have h1 := H₁ C hCL hCe Φ.c hmin Φ.Pd hPn t hf hs hR T D hℓr hℓs (fun j _ => ⟨(hfam j).1, (hfam j).2.1, (hfam j).2.2.1, (hfam j).2.2.2.1⟩) (hU₁.mono (min_le_left _ _)) β' hβ'
    (fun j => t.label.cellsIn Y j) (fun j => if (j : ℕ) + 1 < n then t.label.domainsIn Y j else ∅) (fun j b hb => Label.mem_cellsIn.1 hb) fun j X hX => by
      split_ifs at hX with hj
      · exact ⟨hj, CubeSystem.scaleSet_of_lt hj t.label.ord_le X ▸ (Label.mem_domainsIn.1 hX).2⟩
      · exact absurd hX (notMem_empty _)
  have h2 := H₂ C hCL hCe Φ hcl hP hϱ hM hR₁ (hΦκ ▸ hκ1) hΦJ hΦc h0 hmono t hΩ hrad D hEc (hU₁.mono (min_le_right _ _)) hU.second
  have h3 := H₃ C hCL hCe Φ hcl (hΦκ ▸ hκ1) hΦJ hΦc h0 hmono t (fun i hi => (hrad i hi).2.2.2.2.2.imp_right fun h => h.imp_right And.left) T hRf (hU₂.mono (min_le_left _ _)) hU.rTerm
  have h4 := t.norm_lastPartIn_le D (a := C.spacing 0) (hG := Φ.c.hG) (Y := Y) (U := U.toConfig) (𝔘 := fun j hj X => pairSpace Φ.Pd j ((C.pi j hj).unionSites X) ᾱ₀ ᾱ₁ ᾱ₀) (κ := κ) (by linarith only [hκ1]) hE₀.le
    (fun j _ => (hfam j).1) (hΦ₀ ▸ hΦ₁ ▸ hU.first)
  have h5 := t.norm_couplingPartIn_le hf hR (by omega) (Y := Y) (ᾱ := 1 / (2 * (Real.sqrt N + 1))) (by positivity) (by
      rw [mul_one_div, div_le_div_iff₀ hN1 two_pos]
      linarith only) (hU₂.mono (min_le_right _ _)) T D (fun j => (hfam j).2.2.1) (b := fun l => (if l = n then Cβ * E₀ else 0) + Cβ * Φ.c.Ec l) (fun j => by
      obtain ⟨-, -, -, -, k1, k2⟩ := hfam j
      split_ifs with hj
      · exact (abs_add_le _ _).trans (add_le_add k1 k2)
      · rwa [zero_add]) hU.coupling
  -- the weights
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / (1 - (C.L : ℝ) ^ (-β')) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    have k1 : 0 < (C.L : ℝ) ^ (-β') := Real.rpow_pos_of_pos (by linarith only [hL0]) _
    have k2 := Real.rpow_lt_one_of_one_lt_of_neg hL0 (neg_lt_zero.2 hβ'.1)
    rw [hq, le_div_iff₀ (sub_pos.2 k2)]
    linarith only [k1]
  rw [← hq] at h1 ⊢
  have hEc0 : ∀ l ≤ n, 0 ≤ Φ.c.Ec l := fun l hl => (hrad l hl).2.2.2.2.2.2.2.2
  have hg : ∀ l ≤ n, 1 ≤ (Φ.s.ĝ l ^ 2)⁻¹ := fun l hl => by
    obtain ⟨-, -, -, -, -, -, k1, k2, -⟩ := hrad l hl
    exact (one_le_inv₀ (pow_pos k1 2)).2 (pow_le_one₀ k1.le k2)
  have hsplit : T.regularPartIn D t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + T.rPartIn t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig =
      T.cellPartIn D t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + TermAction.farPartIn D t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + TermAction.lastPartIn D t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig +
        TermAction.secondPartIn D t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig - T.couplingPartIn D t.label Y U.toConfig + T.rPartIn t.label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig := rfl
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)) _)).trans
    ((add_le_add (add_le_add (add_le_add (add_le_add h1 h4) h2) h5) h3).trans ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Nat.cast_nonneg _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) := ⟨_, rfl⟩
  have hterm : ∀ j : Fin n, 0 ≤ (Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.Ec (j + 1) ∧ 0 ≤ (Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1) := fun j => ⟨mul_nonneg (by positivity) (hEc0 _ j.2), mul_nonneg (by positivity) (hcl.ϱ_nonneg _)⟩
  have hS' : S = ∑ j : Fin n with j ≤ i, (Φ.s.ĝ (j + 1) ^ 2)⁻¹ * (Φ.c.Ec (j + 1) + Φ.c.ϱ (j + 1)) := by rw [hS, ← sum_scales_eq_sum_Icc (fun l => (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l)) i]
  have hS0 : 0 ≤ S := hS' ▸ sum_nonneg fun j _ => by rw [mul_add]; exact add_nonneg (hterm j).1 (hterm j).2
  have k2 : ∑ j : Fin n with j ≤ i, B₂ * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.Ec (j + 1)) ≤ B₂ * S := by
    rw [← mul_sum, hS']
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => by rw [mul_add]; exact le_add_of_nonneg_right (hterm j).2) hB₂
  have k3 : ∑ j : Fin n with j ≤ i, B₃ * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1)) ≤ B₃ * S := by
    rw [← mul_sum, hS']
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => by rw [mul_add]; exact le_add_of_nonneg_left (hterm j).1) hB₃
  have k5 : ∑ j : Fin n with j ≤ i, 24 * (C.L : ℝ) ^ 8 * ((if (j : ℕ) + 1 = n then Cβ * E₀ else 0) + Cβ * Φ.c.Ec (j + 1)) ≤ Q * E₀ + Q * S := by
    have hLQ : 24 * (C.L : ℝ) ^ 8 * Cβ = Q := by rw [hQ, hCL]
    have l1 : ∑ j : Fin n with j ≤ i, (if (j : ℕ) + 1 = n then Q * E₀ else 0) ≤ Q * E₀ := by
      have l2 : 0 ≤ Q * E₀ := mul_nonneg hQ0 hE₀.le
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_of_le_one_left l2 (Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => Fin.ext ?_))
      have m1 := (mem_filter.1 ha).2
      have m2 := (mem_filter.1 hb).2
      omega
    have l3 : ∑ j : Fin n with j ≤ i, Q * Φ.c.Ec (j + 1) ≤ Q * S := by
      rw [← mul_sum, hS']
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hQ0
      rw [mul_add]
      exact (le_mul_of_one_le_left (hEc0 _ j.2) (hg _ j.2)).trans (le_add_of_nonneg_right (hterm j).2)
    refine (le_of_eq ?_).trans (add_le_add l1 l3)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_add, ← hLQ]
    split_ifs <;> ring
  rw [← hx, ← hS]
  have l1 : 2 * E₀ * PolymerGrid.D7 * x ≤ 2 * E₀ * PolymerGrid.D7 * q * x := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hq1) hx0
  have l2 : Q * E₀ * x ≤ Q * E₀ * q * x := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hQ0 hE₀.le) hq1) hx0
  have l3 := mul_le_mul_of_nonneg_right k2 hx0
  have l4 := mul_le_mul_of_nonneg_right k3 hx0
  have l5 := mul_le_mul_of_nonneg_right k5 hx0
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  have hBβ := hB₁ β'
  have l6 : 0 ≤ (2 * B₁ β' + 2 * E₀ * PolymerGrid.D7 + Q * E₀) * S * x + (B₂ + B₃ + Q) * q * x := by positivity
  linarith only [l1, l2, l3, l4, l5, l6]

end CoreLean.WilsonLoop

end
