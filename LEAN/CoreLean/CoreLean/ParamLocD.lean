module

public import CoreLean.ParamFieldT
public import CoreLean.ParamLocB
public import CoreLean.ParamLocC

@[expose] public section

/-!
# `prop:parameter-field`(iv): the fixed point and the solution are local

For two pairs whose Green operators and lifts are block-diagonal with respect to `C` with equal `C`-blocks, and whose
operators `Δ^{(2)}` and gradients are local (the `C`-part of the value at the second pair is that at the first pair for
arguments with equal `C`-parts, and the rest of the value at the second pair reads the rest of its argument), the map of
the fixed point at the second pair sends the glued fixed point to itself (`tripleFixedMapCan_local`), so that the
canonical fixed points agree on `C` (`tripleFcan_local`), and so do the reconstructed solutions
(`tripleSolCan_local`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

omit [NeZero N] in
theorem formP_add (C : Set Torus) (A B : Forms) : formP C (A + B) = formP C A + formP C B := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, h]

omit [NeZero N] in
theorem formQ_add (C : Set Torus) (A B : Forms) : formQ C (A + B) = formQ C A + formQ C B := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formQ, h]

omit [NeZero N] in
theorem formP_neg (C : Set Torus) (A : Forms) : formP C (-A) = -formP C A := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, h]

omit [NeZero N] in
theorem formQ_neg (C : Set Torus) (A : Forms) : formQ C (-A) = -formQ C A := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formQ, h]

omit [NeZero N] in
theorem formP_formP (C : Set Torus) (A : Forms) : formP C (formP C A) = formP C A := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, h]

omit [NeZero N] in
theorem formP_formQ (C : Set Torus) (A B : Forms) : formP C (formP C A + formQ C B) = formP C A := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, formQ, h]

omit [NeZero N] in
theorem formQ_formP (C : Set Torus) (A B : Forms) : formQ C (formP C A + formQ C B) = formQ C B := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, formQ, h]

/-- **The `C`-part of the image under block-diagonal Green operators with equal `C`-blocks.** -/
theorem green_formP {hG : G.LieInput} {Z : Set Torus} (C : Set Torus)
    {g₀ g₀' : retainedTripleFineSpace hG Z →ₗ[ℂ] retainedTripleFineSpace hG Z}
    (hGP : ∀ g, formP C (g₀ g).val = (g₀ (spaceP hG Z C g)).val)
    (hGP' : ∀ g, formP C (g₀' g).val = (g₀' (spaceP hG Z C g)).val)
    (hGC : ∀ g, (g₀' (spaceP hG Z C g)).val = (g₀ (spaceP hG Z C g)).val)
    {g g' : retainedTripleFineSpace hG Z} (h : formP C g.val = formP C g'.val) :
    formP C (g₀' g').val = formP C (g₀ g).val := by
  have e : spaceP hG Z C g' = spaceP hG Z C g := Subtype.ext h.symm
  rw [hGP', hGP, e, hGC]

/-- **The rest of the image under a block-diagonal Green operator** reads the rest of the argument. -/
theorem green_formQ {hG : G.LieInput} {Z : Set Torus} (C : Set Torus)
    {g₀ : retainedTripleFineSpace hG Z →ₗ[ℂ] retainedTripleFineSpace hG Z}
    (hGP : ∀ g, formP C (g₀ g).val = (g₀ (spaceP hG Z C g)).val)
    {g g' : retainedTripleFineSpace hG Z} (h : formQ C g.val = formQ C g'.val) :
    formQ C (g₀ g).val = formQ C (g₀ g').val := by
  have hQ : ∀ x : retainedTripleFineSpace hG Z, formQ C (g₀ x).val = (g₀ (x - spaceP hG Z C x)).val := by
    intro x
    rw [formQ_eq_sub, hGP, map_sub, Submodule.coe_sub]
  have e : g - spaceP hG Z C g = g' - spaceP hG Z C g' := by
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_sub]
    show g.val - formP C g.val = g'.val - formP C g'.val
    rw [← formQ_eq_sub, ← formQ_eq_sub, h]
  rw [hQ, hQ, e]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V V' : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op op' : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D D' : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The fixed points of the canonical maps are local** for data and forces with equal `C`-parts. -/
theorem tripleFcan_local (C : Set Torus)
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hsep : ∀ (x : Site (SequenceAverages.N0 S)) (i : Fin 4),
      (S.ef x ∈ C ↔ S.ef (x + unit _ i) ∈ C) ∨ (S.ef x ∉ Z ∧ S.ef (x + unit _ i) ∉ Z))
    (hV : ∀ (x : Site (SequenceAverages.N0 S)) (i : Fin 4), S.ef x ∈ C → S.ef (x + unit _ i) ∈ C →
      V' q₀ i x = V q₀ i x)
    (hGP : ∀ g, formP C ((op q₀).green g).val = ((op q₀).green (spaceP hG Z C g)).val)
    (hGP' : ∀ g, formP C ((op' q₀).green g).val = ((op' q₀).green (spaceP hG Z C g)).val)
    (hGC : ∀ g, ((op' q₀).green (spaceP hG Z C g)).val = ((op q₀).green (spaceP hG Z C g)).val)
    (hqP : ∀ Ab Ab' : retainedTripleFineSpace hG Z, formP C Ab.val = formP C Ab'.val →
      formP C (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V' q₀)
        (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀) Ab'.val)).val =
      formP C (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
        (retainedTripleSource (V q₀) (s q₀)) (op q₀) Ab.val)).val)
    (hgP : ∀ X X' : retainedTripleFineSpace hG Z, formP C X.val = formP C X'.val → u[X.val] ≤ 2 * a₅ →
      u[X'.val] ≤ 2 * a₅ →
      formP C (retainedTripleSetGradient hG Z (V' q₀) (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀)
        (fun Y => tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X').val =
      formP C (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X).val)
    (hgQ : ∀ X X' : retainedTripleFineSpace hG Z, formQ C X.val = formQ C X'.val → u[X.val] ≤ 2 * a₅ →
      u[X'.val] ≤ 2 * a₅ →
      formQ C (retainedTripleSetGradient hG Z (V' q₀) (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀)
        (fun Y => tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X).val =
      formQ C (retainedTripleSetGradient hG Z (V' q₀) (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀)
        (fun Y => tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X').val)
    (Abar f Abar' f' : retainedTripleFineSpace hG Z) (hAA : formP C Abar.val = formP C Abar'.val)
    (hff : formP C f.val = formP C f'.val)
    (hAbar : landauFieldNorm (V q₀) (fun _ => 1) Abar.val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4)
    (hAbar' : landauFieldNorm (V' q₀) (fun _ => 1) Abar'.val ≤ a₅)
    (hf' : landauFieldNorm (V' q₀) (fun _ => 1) f'.val ≤ a₅ / 4) :
    formP C (tripleFcan hG Z (V' q₀) (s' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar' f').val =
      formP C (tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f).val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Abar f
  set F' := tripleFcan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ a₅ Abar' f'
  obtain ⟨hFb, hfix, -⟩ := tripleFcan_spec hFP ha₅ h4 hAbar hf
  obtain ⟨hFb', hfix', -⟩ := tripleFcan_spec hFP' ha₅ h4 hAbar' hf'
  set Gl := glue hG Z C F F'
  have hGl : Gl.val = formP C F.val + formQ C F'.val := glue_val hG Z C F F'
  have hGlb : landauFieldNorm (V' q₀) (fun _ => 1) Gl.val ≤ a₅ := by
    rw [hGl]
    exact (landauFieldNorm_glue_le C (V q₀) (V' q₀) _ (fun _ => zero_le_one) hsep hV F F').trans (max_le hFb hFb')
  -- the sizes of the arguments of the gradients
  have hsz : ∀ (W : Config N (SequenceAverages.N0 S)) (X Y : retainedTripleFineSpace hG Z),
      landauFieldNorm W (fun _ => 1) X.val ≤ a₅ → landauFieldNorm W (fun _ => 1) Y.val ≤ a₅ →
      u[(X + Y).val] ≤ 2 * a₅ := fun W X Y hX hY => by
    have h1 := u_le_landauFieldNorm W (X.val + Y.val)
    have h2 := landauFieldNorm_add_le W (fun _ => 1) (fun _ => zero_le_one) X.val Y.val
    have h3 : ((X + Y : retainedTripleFineSpace hG Z) : Forms) = X.val + Y.val := rfl
    rw [h3]
    linarith only [h1, h2, hX, hY]
  -- the `C`-part and the rest of the image of the glued form
  have hPA : formP C (Gl + Abar').val = formP C (F + Abar).val := by
    rw [Submodule.coe_add, Submodule.coe_add, formP_add, formP_add, hGl, formP_formQ, hAA]
  have hQA : formQ C (Gl + Abar').val = formQ C (F' + Abar').val := by
    rw [Submodule.coe_add, Submodule.coe_add, formQ_add, formQ_add, hGl, formQ_formP]
  have hP : formP C (tripleFixedMapCan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ Abar' f' Gl).val =
      formP C (tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f F).val := by
    unfold tripleFixedMapCan
    rw [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_neg, formP_sub, formP_add, formP_neg, formP_sub, formP_add, formP_neg, hff,
      green_formP C hGP hGP' hGC (hqP Abar Abar' hAA).symm,
      green_formP C hGP hGP' hGC (hgP _ _ hPA.symm (hsz _ F Abar hFb hAbar) (hsz _ Gl Abar' hGlb hAbar')).symm]
  have hQ : formQ C (tripleFixedMapCan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ Abar' f' Gl).val =
      formQ C (tripleFixedMapCan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ Abar' f' F').val := by
    unfold tripleFixedMapCan
    rw [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_neg, formQ_sub, formQ_add, formQ_neg, formQ_sub, formQ_add, formQ_neg,
      green_formQ C hGP' (hgQ _ _ hQA (hsz _ Gl Abar' hGlb hAbar') (hsz _ F' Abar' hFb' hAbar'))]
  have hfixG : tripleFixedMapCan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ Abar' f' Gl = Gl := by
    apply Subtype.ext
    rw [← formP_add_formQ C (tripleFixedMapCan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ Abar' f' Gl).val, hP, hQ, hfix,
      hfix', hGl]
  have hcan : F' = Gl := tripleFcan_eq_of hFP' ha₅ h4 hAbar' hf' Gl hGlb hfixG
  rw [hcan, hGl, formP_formQ]

/-- **The reconstructed solutions are local**: for data with equal `C`-rows and forces with equal `C`-parts. -/
theorem tripleSolCan_local (C : Set Torus)
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hsep : ∀ (x : Site (SequenceAverages.N0 S)) (i : Fin 4),
      (S.ef x ∈ C ↔ S.ef (x + unit _ i) ∈ C) ∨ (S.ef x ∉ Z ∧ S.ef (x + unit _ i) ∉ Z))
    (hV : ∀ (x : Site (SequenceAverages.N0 S)) (i : Fin 4), S.ef x ∈ C → S.ef (x + unit _ i) ∈ C →
      V' q₀ i x = V q₀ i x)
    (hHb : ∀ ν, formP C ((op q₀).H ν).val = ((op q₀).H (rowP Z C ν)).val)
    (hHb' : ∀ ν, formP C ((op' q₀).H ν).val = ((op' q₀).H (rowP Z C ν)).val)
    (hHC : ∀ ν, ((op' q₀).H (rowP Z C ν)).val = ((op q₀).H (rowP Z C ν)).val)
    (hH₀b : ∀ ν, formP C ((op q₀).H₀ ν).val = ((op q₀).H₀ (rowP Z C ν)).val)
    (hH₀b' : ∀ ν, formP C ((op' q₀).H₀ ν).val = ((op' q₀).H₀ (rowP Z C ν)).val)
    (hH₀C : ∀ ν, ((op' q₀).H₀ (rowP Z C ν)).val = ((op q₀).H₀ (rowP Z C ν)).val)
    (hRemP : ∀ Y Y' : Forms, formP C Y = formP C Y' →
      rowP Z C (retainedTripleSetRemainder Z (V' q₀) Y') = rowP Z C (retainedTripleSetRemainder Z (V q₀) Y))
    (hRemQ : ∀ Y Y' : Forms, formQ C Y = formQ C Y' →
      rowQ Z C (retainedTripleSetRemainder Z (V' q₀) Y) = rowQ Z C (retainedTripleSetRemainder Z (V' q₀) Y'))
    (hGP : ∀ g, formP C ((op q₀).green g).val = ((op q₀).green (spaceP hG Z C g)).val)
    (hGP' : ∀ g, formP C ((op' q₀).green g).val = ((op' q₀).green (spaceP hG Z C g)).val)
    (hGC : ∀ g, ((op' q₀).green (spaceP hG Z C g)).val = ((op q₀).green (spaceP hG Z C g)).val)
    (hqP : ∀ Ab Ab' : retainedTripleFineSpace hG Z, formP C Ab.val = formP C Ab'.val →
      formP C (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V' q₀)
        (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀) Ab'.val)).val =
      formP C (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
        (retainedTripleSource (V q₀) (s q₀)) (op q₀) Ab.val)).val)
    (hgP : ∀ X X' : retainedTripleFineSpace hG Z, formP C X.val = formP C X'.val → u[X.val] ≤ 2 * a₅ →
      u[X'.val] ≤ 2 * a₅ →
      formP C (retainedTripleSetGradient hG Z (V' q₀) (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀)
        (fun Y => tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X').val =
      formP C (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X).val)
    (hgQ : ∀ X X' : retainedTripleFineSpace hG Z, formQ C X.val = formQ C X'.val → u[X.val] ≤ 2 * a₅ →
      u[X'.val] ≤ 2 * a₅ →
      formQ C (retainedTripleSetGradient hG Z (V' q₀) (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀)
        (fun Y => tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X).val =
      formQ C (retainedTripleSetGradient hG Z (V' q₀) (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀)
        (fun Y => tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X').val)
    (𝔟 𝔟' : retainedTripleSetRows Z → Mat) (h𝔟 : rowP Z C 𝔟 = rowP Z C 𝔟')
    (f f' : retainedTripleFineSpace hG Z) (hff : formP C f.val = formP C f'.val)
    (hB : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4)
    (hB' : landauFieldNorm (V' q₀) (fun _ => 1) ((op' q₀).H₀ 𝔟').val ≤ a₅)
    (hf' : landauFieldNorm (V' q₀) (fun _ => 1) f'.val ≤ a₅ / 4) :
    formP C (tripleSolCan hG Z (V' q₀) (s' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟' f').val =
      formP C (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟 f).val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set Bb := (op q₀).H₀ 𝔟
  set Bb' := (op' q₀).H₀ 𝔟'
  have hBB : formP C Bb.val = formP C Bb'.val := by
    show formP C ((op q₀).H₀ 𝔟).val = formP C ((op' q₀).H₀ 𝔟').val
    rw [hH₀b, hH₀b', h𝔟, hH₀C]
  have hFF := tripleFcan_local C hFP hFP' ha₅ h4 hsep hV hGP hGP' hGC hqP hgP hgQ Bb f Bb' f' hBB hff hB hf hB' hf'
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Bb f
  set F' := tripleFcan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ a₅ Bb' f'
  obtain ⟨hFb, -, -⟩ := tripleFcan_spec hFP ha₅ h4 hB hf
  obtain ⟨hFb', -, -⟩ := tripleFcan_spec hFP' ha₅ h4 hB' hf'
  have hAA : formP C (F + Bb).val = formP C (F' + Bb').val := by
    rw [Submodule.coe_add, Submodule.coe_add, formP_add, formP_add, hFF, hBB]
  have hsz : ∀ (W : Config N (SequenceAverages.N0 S)) (X Y : retainedTripleFineSpace hG Z),
      landauFieldNorm W (fun _ => 1) X.val ≤ a₅ → landauFieldNorm W (fun _ => 1) Y.val ≤ a₅ →
      u[(X + Y).val] ≤ a₃ := fun W X Y hX hY => by
    have h1 := u_le_landauFieldNorm W (X.val + Y.val)
    have h2 := landauFieldNorm_add_le W (fun _ => 1) (fun _ => zero_le_one) X.val Y.val
    have h3 : ((X + Y : retainedTripleFineSpace hG Z) : Forms) = X.val + Y.val := rfl
    rw [h3]
    linarith only [h1, h2, hX, hY, h4, ha₅]
  have hD := tripleDcan_local C hFP hFP' hHb hHb' hHC hRemP hRemQ (F + Bb) (F' + Bb') hAA
    (hsz _ F Bb hFb hB) (hsz _ F' Bb' hFb' hB')
  unfold tripleSolCan
  simp only
  rw [retainedTripleCompress_self, retainedTripleCompress_self, Submodule.coe_sub, Submodule.coe_sub, formP_sub,
    formP_sub, hHb', hD, hHC, ← hHb, hAA]

end WalkFamilies
end CoreLean
