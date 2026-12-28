module

public import CoreLean.WilsonLoop.Core.StepRegularPairs

@[expose] public section

/-!
# The new regular terms are defined at the arguments of a step

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the restriction of an argument of the new boundary term to a domain in `Λ_{n+1}` lies in the space of pairs of the new regular terms. The
radii of the space are constants, so that this is one smallness condition on the numbers of the step.

The same condition gives the class of the second family, with a neighbourhood.

* `StepReadHolds`: the two memberships for all steps with `t + n' + γ₀ ≤ c₃`.
* `exists_stepRead`: **the number `c₃` exists for small radii `ᾱ₀`, `ᾱ₁`.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

/-- **The arguments of a step whose numbers have a sum of at most `c₃` are read by the new regular terms and by the second family**: the restriction of an argument to a domain `X ⊆ Λ_{n+1}` lies in
the space `𝔘^c_{n+1}(X; α₀, α₁)`, and with a neighbourhood in every class which is given by a condition `𝒪` holding at the arguments and by a representative in this space. -/
def StepReadHolds {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} (P₀ : DerivedConstants hG R₀.L) (e : ℕ) (α₀ α₁ c₃ : ℝ) : Prop :=
  ∀ {C : CubeSystem} (P : PairSpaceParams N C G) {Rr : ℕ} [NeZero Rr] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT Rr) {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
    {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}, C.L = R₀.L → C.eM = e → P.setting.pair.P.SameNumbers P₀ →
    P.setting.pair.P.ϱ ≤ P.setting.pair.layer.ϱb → 2 * (27 + C.L) * C.L ^ P.setting.pair.mc ≤ C.L ^ C.eM → 4 * (C.L ^ (n + 1) + 2) < SequenceAverages.N0 S.seqDom →
    ∀ {rG : ℝ}, G.IsLogRadius rG → Real.exp (20 * C.L * C.M * P.Br * α₀) - 1 ≤ rG → ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ → t + n' + γ₀ ≤ c₃ →
    ∀ {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} (hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X),
      (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ S.hLR).Λ (n + 1) →
    ∀ {𝒪 𝔒 : RealPairSets D₀.toSeqDom N}, IsPairClass G 𝒪 →
      (∀ p ∈ 𝒪 (C.toTorus ((C.pi (n + 1) hk).unionSites X)),
        (∃ A', PairSpaceRep (P.setting.pair.transport D₀.toSeqDom rfl rfl P.setting.pair.mc_le) (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites X)) α₀ α₁ α₀ p.1 p.2 A') →
        p ∈ 𝔒 (C.toTorus ((C.pi (n + 1) hk).unionSites X))) →
    ∀ {Pa : Type} {θ g φ₁ φ₂ : ℝ} {Bo : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {δ : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
      {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {𝒬 : Set (PairOn N (S.termSites k X))}
      {𝒟 : ScaleForms N (SequenceAverages.N0 S.seqDom) → Pa → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))} {F : ScaleForms N (SequenceAverages.N0 S.seqDom)} {p : Pa},
      𝒟 F p ⊆ RepArgs.classRead (S := S.seqDom) G 𝒪 (C.toTorus ((C.pi (n + 1) hk).unionSites X)) →
    ∀ {s : BdArgs N C.size (n + 1) ((ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X)},
      BdArgs.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (rfl : S.termSites k X = _) s ∈
        stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) P.setting.pair.βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p →
      s.1.restrict hXY ∈ WilsonLoop.pairSpace P (n + 1) ((C.pi (n + 1) hk).unionSites X) α₀ α₁ α₀ ∩ innerPairs G (torusOver D₀ hk 𝔒) X

/-- **The new regular terms and the second family are defined at the arguments of a step** whose numbers are small against the radii of the space of pairs. -/
theorem exists_stepRead {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {R₀ : SeqDom} (hR₀ : 28 ≤ R₀.L) {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁)
    {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h)
    (hpg : PairGridGood G hG hGc hconn h hh P₀) :
    ∃ cα : ℝ, 0 < cα ∧ ∀ {e : ℕ}, m₁ ≤ e → R₀.L * (R₁ * R₀.L ^ m₁) < R₀.L ^ e → ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → (R₀.L : ℝ) ^ 2 * α₀ ≤ cα → (R₀.L : ℝ) * α₁ ≤ cα → ∃ c₃ : ℝ, 0 < c₃ ∧ StepReadHolds P₀ e α₀ α₁ c₃ := by
  obtain ⟨c₅, cdl, Crm, cα, h5, hdl, hRm, hcα, HR⟩ := HistoryTests.BoundaryChangeStep.exists_restrict_mem_regular (hG := hG) hGc hconn hR₀ hP₀ hSize hBox hLh hh hpg
  obtain ⟨c₅', cdl', Crm', cα', h5', hdl', hRm', hcα', HC⟩ := HistoryTests.BoundaryChangeStep.exists_restrict_mem_class (hG := hG) hGc hconn hR₀ hP₀ hSize hBox
  refine ⟨min cα cα', lt_min hcα hcα', fun {e} hm₁ hRe {α₀ α₁} hα₀ hα₁ hα0 hα1 => ?_⟩
  have hL0 : (0 : ℝ) < R₀.L := Nat.cast_pos.2 (by omega)
  have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hA : 0 < 20 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ e := mul_pos (mul_pos (by norm_num) (pow_pos hL0 _)) (pow_pos hL0 _)
  have hB : 0 < (R₀.L : ℝ) ^ e := pow_pos hL0 _
  obtain ⟨c₃, h0, k1, k2, k3, k4, k5, k6, k7, k1', k2', k5'⟩ : ∃ c₃ : ℝ, 0 < c₃ ∧ c₃ ≤ c₅ / (20 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ e) ∧ c₃ ≤ cdl / (R₀.L : ℝ) ^ e ∧ c₃ ≤ 1 / 512 / Real.sqrt N ∧ c₃ ≤ 1 / 1024 ∧
      c₃ ≤ α₀ / Crm ∧ c₃ ≤ α₁ ∧ c₃ ≤ α₀ ∧ c₃ ≤ c₅' / (20 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ e) ∧ c₃ ≤ cdl' / (R₀.L : ℝ) ^ e ∧ c₃ ≤ α₀ / Crm' :=
    ⟨min (min (min (c₅ / (20 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ e)) (cdl / (R₀.L : ℝ) ^ e)) (min (1 / 512 / Real.sqrt N) (1 / 1024)))
        (min (min (min (α₀ / Crm) α₁) α₀) (min (min (c₅' / (20 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ e)) (cdl' / (R₀.L : ℝ) ^ e)) (α₀ / Crm'))),
      lt_min (lt_min (lt_min (div_pos h5 hA) (div_pos hdl hB)) (lt_min (div_pos (by norm_num) hN0) (by norm_num)))
        (lt_min (lt_min (lt_min (div_pos hα₀ hRm) hα₁) hα₀) (lt_min (lt_min (div_pos h5' hA) (div_pos hdl' hB)) (div_pos hα₀ hRm'))),
      by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨c₃, h0, ?_⟩
  intro C P Rr _ D₀ H n hk eM₁ R₂ ℓ σ S hCL heC hSN hϱ hmc hN rG hrG hexp t n' γ₀ ht hn' hγ hsum k X hXY hXΛ 𝒪 𝔒 h𝒪 h𝔒 Pa θ g φ₁ φ₂ Bo δ i Nb 𝒬 𝒟 F p h𝒟 s hs
  subst heC
  have ht3 : t ≤ c₃ := by linarith only [hsum, hn', hγ]
  have hn3 : n' ≤ c₃ := by linarith only [hsum, ht, hγ]
  have htn : t + n' ≤ c₃ := by linarith only [hsum, hγ]
  have hγ3 : γ₀ ≤ α₀ := by linarith only [hsum, ht, hn', k7]
  have hRe' : C.L * (R₁ * C.L ^ m₁) < C.L ^ C.eM := by rw [hCL]; exact hRe
  have n3 := (le_div_iff₀' hN0).1 (ht3.trans k3)
  refine ⟨HR P hCL hSN hϱ hmc hm₁ hRe' hN ht hn' hγ (by rw [hCL]; exact (le_div_iff₀' hA).1 (ht3.trans k1)) (by rw [hCL]; exact (le_div_iff₀' hB).1 (htn.trans k2)) n3
    ((hn3.trans k4).trans (by norm_num)) ((le_div_iff₀' hRm).1 (htn.trans k5)) (hn3.trans k6) hγ3 (by rw [hCL]; exact hα0.trans (min_le_left _ _)) (by rw [hCL]; exact hα1.trans (min_le_left _ _)) hrG hexp
    hXY hXΛ hs, ?_⟩
  exact HC D₀ (P.setting.pair.transport D₀.toSeqDom rfl rfl P.setting.pair.mc_le) hCL hSN hϱ hmc hm₁ hRe' hN ht hn' hγ (by rw [hCL]; exact (le_div_iff₀' hA).1 (ht3.trans k1'))
    (by rw [hCL]; exact (le_div_iff₀' hB).1 (htn.trans k2')) n3 (hn3.trans k4) hα₀.le hα₁ ((le_div_iff₀' hRm').1 (htn.trans k5')) (hn3.trans k6) hγ3 (by rw [hCL]; exact hα0.trans (min_le_right _ _))
    (by rw [hCL]; exact hα1.trans (min_le_right _ _)) hXY hXΛ h𝒪 h𝔒 h𝒟 hs

end CoreLean.WilsonLoop

end
