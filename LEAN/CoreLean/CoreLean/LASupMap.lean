module

public import CoreLean.GridBlocks
public import CoreLean.LALocalPreds

@[expose] public section

/-! # The suprema over the sites, bonds, plaquettes, and interior bonds of a set under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": "the grid map carries ... the norms". A supremum over
the elements with a property is unchanged by a map of the indices which carries the property in both directions and
the values (`supOn_eq_of_corr`). For `W = 𝐞⁻¹X ⊂ X̂` and `τ(W) = 𝐞⁻¹X'`, the sites, the bonds, the plaquettes, and the
interior bonds of `X'` are the images of those of `X` (`LALocalPreds`); so the suprema of `ψ`, `A`, `K`, `p`, and of
`∇_UA` agree for functions agreeing at the corresponding places (`sup0On_map`, `sup1On_map`, `sup2On_map`,
`supInteriorOn_map`, `supGradOn_map`).
* `supOn_eq_of_corr`, `sup0On_map`, `sup1On_map`, `sup2On_map`, `supInteriorOn_map`, `supGradOn_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField LatticePaths
  SequenceOperators

/-- **A supremum is carried by a map of the indices** which carries the property and the values, onto the indices with
the property. -/
theorem supOn_eq_of_corr {α β : Type*} {P : α → Prop} {P' : β → Prop} {f : α → ℝ} {f' : β → ℝ} (g : α → β)
    (h₁ : ∀ a, P a → P' (g a) ∧ f' (g a) = f a) (h₂ : ∀ b, P' b → ∃ a, P a ∧ g a = b) :
    RetainedSmallField.supOn P' f' = RetainedSmallField.supOn P f := by
  unfold RetainedSmallField.supOn
  congr 1
  ext t
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := h₂ b hb
    exact ⟨a, ha, (h₁ a ha).2.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨g a, (h₁ a ha).1, (h₁ a ha).2⟩

variable {N : ℕ} {T T' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X₀)
  (hN : 7 ≤ SequenceAverages.N0 T) (hN' : 7 ≤ SequenceAverages.N0 T') {X : Set (Tor (ellT T.L T.mT))}
  {X' : Set (Tor (ellT T'.L T'.mT))} (hW : fineSet T X ⊆ X₀) (hWW : τ.map '' fineSet T X = fineSet T' X')

include hWW in
/-- A site of `X'` is the image of a site of `X`. -/
lemma pre_of_mem {y : Site (SequenceAverages.N0 T')} (hy : y ∈ fineSet T' X') :
    ∃ x ∈ fineSet T X, τ.map x = y := by
  rw [← hWW] at hy; exact hy

include hWW in
/-- **The supremum of a `0`-form on the sites.** -/
theorem sup0On_map {ψ : Form0 N (SequenceAverages.N0 T)} {ψ' : Form0 N (SequenceAverages.N0 T')}
    (hψ : ∀ y ∈ fineSet T X, ψ' (τ.map y) = ψ y) : sup0On T' X' ψ' = sup0On T X ψ := by
  unfold sup0On
  refine supOn_eq_of_corr τ.map (fun a ha => ⟨?_, by simp only [hψ a ha]⟩) fun b hb => ?_
  · rw [← hWW]; exact ⟨a, ha, rfl⟩
  · exact pre_of_mem τ hWW hb

include hN hN' hW hWW in
/-- **The supremum of a `1`-form on the bonds.** -/
theorem sup1On_map {A : Form1 N (SequenceAverages.N0 T)} {A' : Form1 N (SequenceAverages.N0 T')}
    (hA : ∀ μ y, y ∈ bondsOf (fineSet T X) μ → A' (τ.σ μ) (τ.map y) = A μ y) :
    sup1On T' X' A' = sup1On T X A := by
  unfold sup1On
  refine supOn_eq_of_corr (fun q : Fin 4 × Site (SequenceAverages.N0 T) => (τ.σ q.1, τ.map q.2))
    (fun a ha => ⟨?_, by simp only [hA a.1 a.2 ha]⟩) fun b hb => ?_
  · show τ.map a.2 ∈ bondsOf (fineSet T' X') (τ.σ a.1)
    rw [← hWW, bondsOf_mapW_iff τ hN hN' hW (hW ha.1)]; exact ha
  · obtain ⟨x, hx, hxe⟩ := pre_of_mem τ hWW hb.1
    obtain ⟨κ, hκ⟩ := τ.σ.surjective b.1
    refine ⟨(κ, x), ?_, by rw [hxe, hκ]⟩
    have hb' : τ.map x ∈ bondsOf (fineSet T' X') (τ.σ κ) := by rw [hxe, hκ]; exact hb
    rw [← hWW, bondsOf_mapW_iff τ hN hN' hW (hW hx)] at hb'
    exact hb'

include hN hN' hW hWW in
/-- **The supremum of a `2`-form on the plaquettes.** -/
theorem sup2On_map {K : Form2 N (SequenceAverages.N0 T)} {K' : Form2 N (SequenceAverages.N0 T')}
    (hK : ∀ μ ν y, PlaqIn (fineSet T X) μ ν y → K' (τ.σ μ) (τ.σ ν) (τ.map y) = K μ ν y) :
    sup2On T' X' K' = sup2On T X K := by
  unfold sup2On
  have hp : ∀ μ ν {y : Site (SequenceAverages.N0 T)}, y ∈ X₀ →
      (PlaqIn (fineSet T' X') (τ.σ μ) (τ.σ ν) (τ.map y) ↔ PlaqIn (fineSet T X) μ ν y) := fun μ ν y hy => by
    have := plaqIn_ofs_mapW_iff τ hN hN' hW hy μ (c := 0) (by norm_num) μ ν
    simp only [Pi.single_zero, ofs_zero] at this
    rw [← hWW]; exact this
  refine supOn_eq_of_corr (fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 T) => (τ.σ q.1, τ.σ q.2.1, τ.map q.2.2))
    (fun a ha => ⟨⟨τ.σ.injective.ne ha.1, (hp a.1 a.2.1 (hW ha.2.1)).2 ha.2⟩, by simp only [hK a.1 a.2.1 a.2.2 ha.2]⟩)
    fun b hb => ?_
  obtain ⟨x, hx, hxe⟩ := pre_of_mem τ hWW hb.2.1
  obtain ⟨κ, hκ⟩ := τ.σ.surjective b.1
  obtain ⟨ρ, hρ⟩ := τ.σ.surjective b.2.1
  exact ⟨(κ, ρ, x), ⟨fun h => hb.1 (by rw [← hκ, ← hρ]; exact congrArg τ.σ h),
    (hp κ ρ (hW hx)).1 (by rw [hxe, hκ, hρ]; exact hb.2)⟩, by rw [hxe, hκ, hρ]⟩

include hN hN' hW hWW in
/-- **The supremum of a `1`-form on the interior bonds.** -/
theorem supInteriorOn_map {p : Form1 N (SequenceAverages.N0 T)} {p' : Form1 N (SequenceAverages.N0 T')}
    (hp : ∀ μ y, IsInteriorBond T (fineSet T X) μ y → p' (τ.σ μ) (τ.map y) = p μ y) :
    supInteriorOn T' X' p' = supInteriorOn T X p := by
  unfold supInteriorOn
  have hi : ∀ μ {y : Site (SequenceAverages.N0 T)}, y ∈ X₀ →
      (IsInteriorBond T' (fineSet T' X') (τ.σ μ) (τ.map y) ↔ IsInteriorBond T (fineSet T X) μ y) := fun μ y hy => by
    rw [← hWW]; exact interior_mapW_iff τ hN hN' hW hy μ
  refine supOn_eq_of_corr (fun q : Fin 4 × Site (SequenceAverages.N0 T) => (τ.σ q.1, τ.map q.2))
    (fun a ha => ⟨(hi a.1 (hW ha.1.1)).2 ha, by simp only [hp a.1 a.2 ha]⟩) fun b hb => ?_
  obtain ⟨x, hx, hxe⟩ := pre_of_mem τ hWW hb.1.1
  obtain ⟨κ, hκ⟩ := τ.σ.surjective b.1
  exact ⟨(κ, x), (hi κ (hW hx)).1 (by rw [hxe, hκ]; exact hb), by rw [hxe, hκ]⟩

include hN hN' hW hWW in
/-- **The supremum of the covariant differences `∇_UA` on the plaquettes.** -/
theorem supGradOn_map (ha : PairConcrete.aC T' = PairConcrete.aC T) {U : Config N (SequenceAverages.N0 T)}
    {U' : Config N (SequenceAverages.N0 T')} (hU : ∀ μ y, y ∈ bondsOf (fineSet T X) μ → U' (τ.σ μ) (τ.map y) = U μ y)
    {A : Form1 N (SequenceAverages.N0 T)} {A' : Form1 N (SequenceAverages.N0 T')}
    (hA : ∀ ν y, y ∈ fineSet T X → A' (τ.σ ν) (τ.map y) = A ν y) :
    supGradOn T' X' U' A' = supGradOn T X U A := by
  unfold supGradOn
  have hp : ∀ μ ν {y : Site (SequenceAverages.N0 T)}, y ∈ X₀ →
      (PlaqIn (fineSet T' X') (τ.σ μ) (τ.σ ν) (τ.map y) ↔ PlaqIn (fineSet T X) μ ν y) := fun μ ν y hy => by
    have := plaqIn_ofs_mapW_iff τ hN hN' hW hy μ (c := 0) (by norm_num) μ ν
    simp only [Pi.single_zero, ofs_zero] at this
    rw [← hWW]; exact this
  have hN3 : 3 ≤ SequenceAverages.N0 T := by omega
  have hN3' : 3 ≤ SequenceAverages.N0 T' := by omega
  refine supOn_eq_of_corr (fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 T) => (τ.σ q.1, τ.σ q.2.1, τ.map q.2.2))
    (fun a hpa => ⟨(hp a.1 a.2.1 (hW hpa.1)).2 hpa, ?_⟩) fun b hb => ?_
  · obtain ⟨h0, h1, -, -⟩ := hpa
    have hb : a.2.2 ∈ bondsOf (fineSet T X) a.1 := ⟨h0, h1⟩
    show ‖Transports.gradU (PairConcrete.aC T') U' A' (τ.σ a.1, τ.σ a.2.1) (τ.map a.2.2)‖ =
      ‖Transports.gradU (PairConcrete.aC T) U A (a.1, a.2.1) a.2.2‖
    simp only [Transports.gradU, Dfw]
    rw [← τ.map_add_unit hN3 hN3' a.1 (hW h0) (hW h1), hU a.1 a.2.2 hb, hA a.2.1 _ h0, hA a.2.1 _ h1, ha]
  · obtain ⟨x, hx, hxe⟩ := pre_of_mem τ hWW hb.1
    obtain ⟨κ, hκ⟩ := τ.σ.surjective b.1
    obtain ⟨ρ, hρ⟩ := τ.σ.surjective b.2.1
    exact ⟨(κ, ρ, x), (hp κ ρ (hW hx)).1 (by rw [hxe, hκ, hρ]; exact hb), by rw [hxe, hκ, hρ]⟩

end GridMaps
end CoreLean
