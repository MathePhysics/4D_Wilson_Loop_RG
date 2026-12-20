import CoreLean.ParamLocD
import CoreLean.ParamFieldT

/-! # The function of a triple under a correspondence of two settings

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the function of the fluctuation with parameters
is the function of the triple which they form" (`prop:parameter-field`), so it is carried as soon as the triple and the
objects of its equations are. For two settings on tori `𝕋`, `𝕋'` with sets `Z`, `Z'`, a linear map `Θ_F` of the
supported forms on `Z` to those on `Z'` and a map `Θ_R` of the rows of `Z` to those of `Z'` which intertwine
* the operators: `H'(Θ_Rν) = Θ_F(Hν)`, `H₀'(Θ_Rν) = Θ_F(H₀ν)`, `G̃'(Θ_Fg) = Θ_F(G̃g)`,
* the remainder of the constraint: `𝖢'(Θ_FY) = Θ_R𝖢(Y)`,
* the compressed quadratic operator and the gradients formed with the canonical linearising steps,
and which do not increase the norms (`u[·]`, the field norm, the layer norm) and keep the values in `𝔤^c`, the canonical
linearising step, fixed point, and reconstructed solution of the second setting at the images are the images of those
of the first: the image of the object of the first setting satisfies the conditions which determine the object of the
second (`tripleDcan_eq_of`, `tripleFcan_eq_of`, by the conclusions of `prop:triple-set` in the second setting), and it
exists by those in the first.
* `tripleDcan_transport`, `tripleFcan_transport`, `tripleSolCan_transport`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators WalkLocal

variable {N : ℕ} [NeZero N] {S S' : SeqDom} {G : GaugeGroup N}

local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} {Z' : Set (Tor (ellT S'.L S'.mT))}
  {q₀ : E} {q₀' : E'} {V : E → Config N (SequenceAverages.N0 S)} {V' : E' → Config N (SequenceAverages.N0 S')}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {s' : E' → Form2 N (SequenceAverages.N0 S') × Form0 N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S')}
  {op : E → RetainedTripleSetOperators hG Z} {op' : E' → RetainedTripleSetOperators hG Z'}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace (S := S) hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}
  {D' : E' × retainedTripleFineSpace (S := S') hG Z' → (retainedTripleSetRows (S := S') Z' → Matrix (Fin N) (Fin N) ℂ)}

/-- **The canonical linearising step is carried** (see the module documentation). -/
theorem tripleDcan_transport
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hLL : S'.L = S.L)
    (ΘF : retainedTripleFineSpace (S := S) hG Z →ₗ[ℂ] retainedTripleFineSpace (S := S') hG Z')
    (ΘR : (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ) → (retainedTripleSetRows (S := S') Z' → Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ ν, (op' q₀').H (ΘR ν) = ΘF ((op q₀).H ν))
    (hRem : ∀ Y : retainedTripleFineSpace (S := S) hG Z,
      retainedTripleSetRemainder Z' (V' q₀') (ΘF Y).val = ΘR (retainedTripleSetRemainder Z (V q₀) Y.val))
    (hRL : ∀ ν, (∀ c, ν c ∈ G.lieC) → ∀ c, ΘR ν c ∈ G.lieC)
    (hRb : ∀ ν, retainedTripleSetLayerNorm Z' (fun _ => 1) (ΘR ν) ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν)
    (hu : ∀ A : retainedTripleFineSpace (S := S) hG Z, u[(ΘF A).val] ≤ u[A.val])
    (A : retainedTripleFineSpace (S := S) hG Z) (hA : u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    tripleDcan hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B) (ΘF A) =
      ΘR (tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A) := by
  have hA' : u[(ΘF A).val] ≤ retainedLinearisingRadius S'.L c₄ κ κ' B := by
    rw [hLL]; exact (hu A).trans hA
  rw [tripleDcan_eq_base hFP hA, tripleDcan_eq_base hFP' hA']
  have hFP0 := hFP
  have hFP0' := hFP'
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP0 hFP0'
  obtain ⟨-, hEq, hLie, hb, -⟩ := hFP0.1 A hA
  obtain ⟨-, -, -, -, hUni'⟩ := hFP0'.1 (ΘF A) hA'
  have he : D (q₀, A) = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H (D (q₀, A))).val := hEq.self_of_nhds
  -- the image of the step of the first setting solves the problem of the second
  have hfix : ΘR (D (q₀, A)) =
      retainedTripleSetRemainder Z' (V' q₀') (ΘF A - (op' q₀').H (ΘR (D (q₀, A)))).val := by
    rw [hH, ← map_sub, hRem, ← he]
  have hb' : retainedTripleSetLayerNorm Z' (fun _ => 1) (ΘR (D (q₀, A))) ≤ retainedLinearisingRadius S'.L c₄ κ κ' B := by
    rw [hLL]; exact (hRb _).trans hb
  exact (hUni' _ (hRL _ hLie) hb' hfix).symm

/-- **The canonical fixed point is carried** (see the module documentation). -/
theorem tripleFcan_transport
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hLL : S'.L = S.L) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (ΘF : retainedTripleFineSpace (S := S) hG Z →ₗ[ℂ] retainedTripleFineSpace (S := S') hG Z')
    (hGr : ∀ g, (op' q₀').green (ΘF g) = ΘF ((op q₀).green g))
    (hQ : ∀ Ab : retainedTripleFineSpace (S := S) hG Z,
      retainedTripleCompress hG Z' (retainedTripleSetQuadraticOperator hG Z' (V' q₀')
        (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀') (ΘF Ab).val) =
      ΘF (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
        (retainedTripleSource (V q₀) (s q₀)) (op q₀) Ab.val)))
    (hgr : ∀ X : retainedTripleFineSpace (S := S) hG Z, u[X.val] ≤ 2 * a₅ →
      retainedTripleSetGradient hG Z' (V' q₀') (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀')
        (fun Y => tripleDcan hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B)
          (retainedTripleCompress hG Z' Y)) (ΘF X) =
      ΘF (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X))
    (hN : ∀ A : retainedTripleFineSpace (S := S) hG Z,
      landauFieldNorm (V' q₀') (fun _ => 1) (ΘF A).val ≤ landauFieldNorm (V q₀) (fun _ => 1) A.val)
    (Abar f : retainedTripleFineSpace (S := S) hG Z)
    (hAbar : landauFieldNorm (V q₀) (fun _ => 1) Abar.val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    tripleFcan hG Z' (V' q₀') (s' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B) a₅ (ΘF Abar) (ΘF f) =
      ΘF (tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f) := by
  have h4' : 4 * a₅ ≤ retainedLinearisingRadius S'.L c₄ κ κ' B := by rw [hLL]; exact h4
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Abar f
  obtain ⟨hFb, hfix, -⟩ := tripleFcan_spec hFP ha₅ h4 hAbar hf
  have hAbar' := (hN Abar).trans hAbar
  have hf' := (hN f).trans hf
  have hsz : u[(F + Abar).val] ≤ 2 * a₅ := by
    have h1 := u_le_landauFieldNorm (V q₀) (F.val + Abar.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) F.val Abar.val
    have h3 : ((F + Abar : retainedTripleFineSpace (S := S) hG Z) : Form1 N (SequenceAverages.N0 S)) = F.val + Abar.val := rfl
    rw [h3]
    linarith only [h1, h2, hFb, hAbar]
  -- the image of the fixed point is a fixed point of the map of the second setting
  have hfixT : tripleFixedMapCan hG Z' (V' q₀') (s' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B)
      (ΘF Abar) (ΘF f) (ΘF F) = ΘF F := by
    have hfix2 : tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f F = F := hfix
    conv_rhs => rw [← hfix2]
    unfold tripleFixedMapCan
    rw [← map_add, hgr _ hsz, hQ, hGr, hGr, map_sub, map_add, map_neg]
  exact tripleFcan_eq_of hFP' ha₅ h4' hAbar' hf' (ΘF F) ((hN F).trans hFb) hfixT

/-- **The reconstructed solution is carried** (see the module documentation). -/
theorem tripleSolCan_transport
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hLL : S'.L = S.L) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (ΘF : retainedTripleFineSpace (S := S) hG Z →ₗ[ℂ] retainedTripleFineSpace (S := S') hG Z')
    (ΘR : (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ) → (retainedTripleSetRows (S := S') Z' → Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ ν, (op' q₀').H (ΘR ν) = ΘF ((op q₀).H ν))
    (hH₀ : ∀ ν, (op' q₀').H₀ (ΘR ν) = ΘF ((op q₀).H₀ ν))
    (hGr : ∀ g, (op' q₀').green (ΘF g) = ΘF ((op q₀).green g))
    (hRem : ∀ Y : retainedTripleFineSpace (S := S) hG Z,
      retainedTripleSetRemainder Z' (V' q₀') (ΘF Y).val = ΘR (retainedTripleSetRemainder Z (V q₀) Y.val))
    (hRL : ∀ ν, (∀ c, ν c ∈ G.lieC) → ∀ c, ΘR ν c ∈ G.lieC)
    (hRb : ∀ ν, retainedTripleSetLayerNorm Z' (fun _ => 1) (ΘR ν) ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν)
    (hu : ∀ A : retainedTripleFineSpace (S := S) hG Z, u[(ΘF A).val] ≤ u[A.val])
    (hQ : ∀ Ab : retainedTripleFineSpace (S := S) hG Z,
      retainedTripleCompress hG Z' (retainedTripleSetQuadraticOperator hG Z' (V' q₀')
        (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀') (ΘF Ab).val) =
      ΘF (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
        (retainedTripleSource (V q₀) (s q₀)) (op q₀) Ab.val)))
    (hgr : ∀ X : retainedTripleFineSpace (S := S) hG Z, u[X.val] ≤ 2 * a₅ →
      retainedTripleSetGradient hG Z' (V' q₀') (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀')
        (fun Y => tripleDcan hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B)
          (retainedTripleCompress hG Z' Y)) (ΘF X) =
      ΘF (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X))
    (hN : ∀ A : retainedTripleFineSpace (S := S) hG Z,
      landauFieldNorm (V' q₀') (fun _ => 1) (ΘF A).val ≤ landauFieldNorm (V q₀) (fun _ => 1) A.val)
    (𝔟 : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ) (f : retainedTripleFineSpace (S := S) hG Z)
    (hB : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    tripleSolCan hG Z' (V' q₀') (s' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B) a₅ (ΘR 𝔟) (ΘF f) =
      ΘF (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟 f) := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set Bb := (op q₀).H₀ 𝔟
  have hFF := tripleFcan_transport hFP hFP' hLL ha₅ h4 ΘF hGr hQ hgr hN Bb f hB hf
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Bb f
  obtain ⟨hFb, -, -⟩ := tripleFcan_spec hFP ha₅ h4 hB hf
  have hsz : u[(F + Bb).val] ≤ a₃ := by
    have h1 := u_le_landauFieldNorm (V q₀) (F.val + Bb.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) F.val Bb.val
    have h3 : ((F + Bb : retainedTripleFineSpace (S := S) hG Z) : Form1 N (SequenceAverages.N0 S)) = F.val + Bb.val := rfl
    rw [h3]
    linarith only [h1, h2, hFb, hB, h4, ha₅]
  have hD := tripleDcan_transport hFP hFP' hLL ΘF ΘR hH hRem hRL hRb hu (F + Bb) hsz
  unfold tripleSolCan
  simp only
  rw [retainedTripleCompress_self, retainedTripleCompress_self, hH₀, hFF, ← map_add, hD, hH, ← map_sub]

end WalkFamilies
end CoreLean
