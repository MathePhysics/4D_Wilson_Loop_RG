module

public import CoreLean.WalkScalarDirichletTranspose
public import CoreLean.GridLocal

@[expose] public section

/-! # The walk terms under grid maps: the abstract steps

The transposed walk term `G'^T_ω = (-1)^{|ω|}E'_{□_n}⋯E'_{□₁}F_{□₀}` is a composition of the factors of the cubes of the
walk; a linear map which intertwines each factor with the factor of the image cube intertwines the terms
(`applyE_transport`, `walkTermT_transport`). The multiplication by a function `h` is intertwined with that by `h'` when
`h' ∘ τ = h` at the sites of `X` where either side does not vanish, and the supports are carried (`mul_transport`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open WalksG

/-- **A map intertwining the factors intertwines their compositions along a list.** -/
lemma applyE_transport {V V' D D' : Type*} (J : V → V') (E : D → V → V) (E' : D' → V' → V') (φ : D → D') :
    ∀ (l : List D), (∀ q ∈ l, ∀ μ, E' (φ q) (J μ) = J (E q μ)) → ∀ μ,
      applyE E' (l.map φ) (J μ) = J (applyE E l μ)
  | [], _, _ => rfl
  | q :: l, h, μ => by
    simp only [List.map_cons, applyE]
    rw [applyE_transport J E E' φ l (fun q' hq' => h q' (List.mem_cons_of_mem q hq')), h q List.mem_cons_self]

/-- **A linear map intertwining the factors of the cubes of a walk intertwines the transposed walk terms.** -/
lemma walkTermT_transport {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] {D D' : Type*}
    (J : V →ₗ[ℂ] V') (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) (Δ' : V' →L[ℂ] V') (h' G' : D' → V' →L[ℂ] V')
    (φ : D → D') (q₀ : D) (l : List D)
    (hF : ∀ μ, Ffac h' G' (φ q₀) (J μ) = J (Ffac h G q₀ μ))
    (hE : ∀ q ∈ l, ∀ μ, Epfac Δ' h' G' (φ q) (J μ) = J (Epfac Δ h G q μ)) (w : V) :
    walkTermT Δ' h' G' (φ q₀) (l.map φ) (J w) = J (walkTermT Δ h G q₀ l w) := by
  unfold walkTermT
  rw [List.length_map, ← List.map_reverse, hF, applyE_transport J (Epfac Δ h G) (Epfac Δ' h' G') φ l.reverse
    (fun q hq => hE q (List.mem_reverse.1 hq)), map_smul]

variable {T T' : Lattices.SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The multiplications by functions related by a grid map are intertwined by the transports**, when the support of
`h` lies in the sets of both transports and that of `h'` in the image of `X`. -/
lemma mul_transport {N : ℕ} (τ : GridMap T T' n X) {Y₁ Y₂ : Set (Site (SequenceAverages.N0 T))}
    (h : Site (SequenceAverages.N0 T) → ℝ) (h' : Site (SequenceAverages.N0 T') → ℝ)
    (hsupp : ∀ z, h z ≠ 0 → z ∈ Y₁ ∧ z ∈ Y₂ ∧ z ∈ X) (hsupp' : ∀ y, h' y ≠ 0 → ∃ z ∈ X, τ.map z = y)
    (hmap : ∀ z ∈ X, h z ≠ 0 ∨ h' (τ.map z) ≠ 0 → h' (τ.map z) = h z)
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    (fun y => ((h' y : ℝ) : ℂ) • τ.transportL Y₁ g y) = τ.transportL Y₂ (fun z => ((h z : ℝ) : ℂ) • g z) := by
  funext y
  by_cases hy : ∃ z ∈ X, τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := hy
    have hhz : h' (τ.map z) = h z := by
      by_cases h1 : h z ≠ 0 ∨ h' (τ.map z) ≠ 0
      · exact hmap z hz h1
      · push Not at h1
        rw [h1.1, h1.2]
    rw [hhz]
    by_cases h0 : h z = 0
    · rw [h0, Complex.ofReal_zero, zero_smul]
      by_cases hz2 : z ∈ Y₂
      · rw [τ.transportL_map_mem _ hz hz2, h0, Complex.ofReal_zero, zero_smul]
      · rw [τ.transportL_map_nmem _ hz hz2]
    · obtain ⟨h1, h2, -⟩ := hsupp z h0
      rw [τ.transportL_map_mem _ hz h1, τ.transportL_map_mem _ hz h2]
  · have h0 : h' y = 0 := by
      by_contra hne
      exact hy (hsupp' y hne)
    rw [h0, Complex.ofReal_zero, zero_smul, τ.transportL_nmem _ fun ⟨z, ⟨_, hzX⟩, hzy⟩ => hy ⟨z, hzX, hzy⟩]

/-- **The multiplications by functions related by a grid map, on arguments related on the support.** -/
lemma mul_transport' {N : ℕ} (τ : GridMap T T' n X) {Y : Set (Site (SequenceAverages.N0 T))}
    (h : Site (SequenceAverages.N0 T) → ℝ) (h' : Site (SequenceAverages.N0 T') → ℝ)
    (hsupp : ∀ z, h z ≠ 0 → z ∈ Y ∧ z ∈ X) (hsupp' : ∀ y, h' y ≠ 0 → ∃ z ∈ X, τ.map z = y)
    (hmap : ∀ z ∈ X, h z ≠ 0 ∨ h' (τ.map z) ≠ 0 → h' (τ.map z) = h z)
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (g' : Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) (hg : ∀ z ∈ X, h z ≠ 0 → g' (τ.map z) = g z) :
    (fun y => ((h' y : ℝ) : ℂ) • g' y) = τ.transportL Y (fun z => ((h z : ℝ) : ℂ) • g z) := by
  funext y
  by_cases hy : ∃ z ∈ X, τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := hy
    have hhz : h' (τ.map z) = h z := by
      by_cases h1 : h z ≠ 0 ∨ h' (τ.map z) ≠ 0
      · exact hmap z hz h1
      · push Not at h1
        rw [h1.1, h1.2]
    rw [hhz]
    by_cases h0 : h z = 0
    · rw [h0, Complex.ofReal_zero, zero_smul]
      by_cases hzY : z ∈ Y
      · rw [τ.transportL_map_mem _ hz hzY, h0, Complex.ofReal_zero, zero_smul]
      · rw [τ.transportL_map_nmem _ hz hzY]
    · rw [τ.transportL_map_mem _ hz (hsupp z h0).1, hg z hz h0]
  · have h0 : h' y = 0 := by
      by_contra hne
      exact hy (hsupp' y hne)
    rw [h0, Complex.ofReal_zero, zero_smul, τ.transportL_nmem _ fun ⟨z, ⟨_, hzX⟩, hzy⟩ => hy ⟨z, hzX, hzy⟩]

/-- **A map intertwining the operators of a list intertwines their products.** -/
lemma list_prod_transport {V V' D D' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (J : V → V') (A : D → Module.End ℂ V) (A' : D' → Module.End ℂ V') (φ : D → D') :
    ∀ (l : List D), (∀ q ∈ l, ∀ v, A' (φ q) (J v) = J (A q v)) → ∀ v,
      ((l.map φ).map A').prod (J v) = J ((l.map A).prod v)
  | [], _, _ => rfl
  | q :: l, h, v => by
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [list_prod_transport J A A' φ l (fun q' hq' => h q' (List.mem_cons_of_mem q hq')), h q List.mem_cons_self]

end GridMaps
end CoreLean
