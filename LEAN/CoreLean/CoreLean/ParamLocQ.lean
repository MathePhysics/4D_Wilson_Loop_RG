module

public import CoreLean.ParamLocP

@[expose] public section

/-!
# `prop:parameter-field`(iv) at two pairs

`tripleSolCan_local_geom`: for a component `C` of `Z` (`LocGeom`), two pairs whose configurations agree on the bonds of
`C`, whose triples are block-diagonal with equal `C`-blocks, and whose compressed currents have equal `C`-parts, the
reconstructed solutions agree on `C` for data with equal `C`-rows and forces with equal `C`-parts in the balls: the
inputs of `tripleSolCan_local` are the locality of the remainder (`remainder_rowP`, `remainder_rowQ`), of `Δ^{(2)}`
(`tripleSetQuadOp_formP`), and of the gradient (`gradP_local` for `C` and for its complement).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V V' : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op op' : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D D' : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **`prop:parameter-field`(iv) at two pairs.** -/
theorem tripleSolCan_local_geom {C : Set Torus} (hg : LocGeom (S := S) Z C)
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' q₀ i x = V q₀ i x)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h2 : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit (V q₀) b.val) 0)
    (h2' : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit (V' q₀) b.val) 0)
    (hHb : ∀ ν, formP C ((op q₀).H ν).val = ((op q₀).H (rowP Z C ν)).val)
    (hHb' : ∀ ν, formP C ((op' q₀).H ν).val = ((op' q₀).H (rowP Z C ν)).val)
    (hHC : ∀ ν, ((op' q₀).H (rowP Z C ν)).val = ((op q₀).H (rowP Z C ν)).val)
    (hH₀b : ∀ ν, formP C ((op q₀).H₀ ν).val = ((op q₀).H₀ (rowP Z C ν)).val)
    (hH₀b' : ∀ ν, formP C ((op' q₀).H₀ ν).val = ((op' q₀).H₀ (rowP Z C ν)).val)
    (hH₀C : ∀ ν, ((op' q₀).H₀ (rowP Z C ν)).val = ((op q₀).H₀ (rowP Z C ν)).val)
    (hGP : ∀ g, formP C ((op q₀).green g).val = ((op q₀).green (spaceP hG Z C g)).val)
    (hGP' : ∀ g, formP C ((op' q₀).green g).val = ((op' q₀).green (spaceP hG Z C g)).val)
    (hGC : ∀ g, ((op' q₀).green (spaceP hG Z C g)).val = ((op q₀).green (spaceP hG Z C g)).val)
    (hJ : formP C (retainedTripleCompress hG Z (retainedTripleSource (V q₀) (s q₀))).val =
      formP C (retainedTripleCompress hG Z (retainedTripleSource (V' q₀) (s' q₀))).val)
    (𝔟 𝔟' : retainedTripleSetRows Z → Mat) (h𝔟 : rowP Z C 𝔟 = rowP Z C 𝔟')
    (f f' : retainedTripleFineSpace hG Z) (hff : formP C f.val = formP C f'.val)
    (hB : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4)
    (hB' : landauFieldNorm (V' q₀) (fun _ => 1) ((op' q₀).H₀ 𝔟').val ≤ a₅)
    (hf' : landauFieldNorm (V' q₀) (fun _ => 1) f'.val ≤ a₅ / 4) :
    formP C (tripleSolCan hG Z (V' q₀) (s' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟' f').val =
      formP C (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟 f).val := by
  have h2a : ∀ X : retainedTripleFineSpace hG Z, u[X.val] ≤ 2 * a₅ →
      u[X.val] < retainedLinearisingRadius S.L c₄ κ κ' B := fun X hX => by linarith only [hX, h4, ha₅]
  have hHbQ : ∀ (o : RetainedTripleSetOperators hG Z), (∀ ν, formP C (o.H ν).val = (o.H (rowP Z C ν)).val) →
      ∀ ν, formP Cᶜ (o.H ν).val = (o.H (rowP Z Cᶜ ν)).val := fun o h ν => by
    rw [formP_compl, rowP_compl]; exact lift_formQ o.H h ν
  refine tripleSolCan_local C hFP hFP' ha₅ h4 hg.bond (fun x i => hV i x) hHb hHb' hHC hH₀b hH₀b' hH₀C
    (fun Y Y' hY => remainder_rowP hn hRM hg.cubeP (V q₀) (V' q₀) hV Y Y' hY)
    (fun Y Y' hY => remainder_rowQ hn hRM hg.cubeQ (V' q₀) Y Y' hY) hGP hGP' hGC
    (fun Ab Ab' hAA => tripleSetQuadOp_formP hG hn hRM hg.cubeP hg.cubeQ (V q₀) (V' q₀) hV h2 h2' hHb hHC _ _ hJ
      Ab.val Ab'.val hAA)
    (fun X X' hXX hX hX' => gradP_local hg hFP hFP' hV hn hRM h2 h2' hHb hHb' hHC hJ X X' hXX (h2a X hX) (h2a X' hX'))
    (fun X X' hXX hX hX' => ?_) 𝔟 𝔟' h𝔟 f f' hff hB hf hB' hf'
  have h := gradP_local hg.compl hFP' hFP' (fun _ _ _ _ => rfl) hn hRM h2' h2' (hHbQ _ hHb') (hHbQ _ hHb')
    (fun _ => rfl) rfl X' X (by rw [formP_compl, formP_compl]; exact hXX.symm) (h2a X' hX') (h2a X hX)
  rw [formP_compl, formP_compl] at h
  exact h

end WalkFamilies
end CoreLean
