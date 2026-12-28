module

public import CoreLean.AA2e
public import CoreLean.RetainedLandauBoxRegular

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA2f: the gauge of the cube

`prop:landau-variants` (`RetainedBoxGaugeTheorem`, with `R₁ = 21L`) on the cover box `□^g` of `□̃^{r+9}` at the cell
width `w = L^{m₁+j}`, with the side `M' = max cells · L^{m₁} ≤ 2(r + 10)L^{m_w} + 2L^{m₁} ≤ M_⋆` in the unit `a_j`
(`boxCells_le`), the gauge field `U` reduced from the cover, and the number `L³t`: the cover bounds of the plaquettes
and the currents on `□^e` come from `retained_base_cover_field_bounds` on a set `Z` for which the points of `□^e` lie in
`Z ∩ Ω_{j−1}` (AA2e: `Z = Y^{♯∼}`, and `Z` a support of the step).
* `boxCells_le`, `cube_box_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

theorem boxCells_le {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {q : (WalkBridge.toScales S hM hR).Idx} (m m₁ : ℕ) (hw : Odd (S.L ^ (m₁ + (q.1 : ℕ)))) (μ : Fin 4) :
    (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q m) (cubeHi hM hR q m)
      (cubeLo_le_hi hM hR q m)).cells μ * S.L ^ m₁ ≤ 2 * (m + 1) * S.L ^ S.mM + 2 * S.L ^ m₁ := by
  have h := boxOf_cells_mul_le hw (cubeLo_le_hi hM hR q m) μ
  rw [cubeHi_sub_lo] at h
  set c := (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q m) (cubeHi hM hR q m)
      (cubeLo_le_hi hM hR q m)).cells μ
  have hpos : 0 < S.L ^ (q.1 : ℕ) := pow_pos S.Lpos _
  have h' : (c * S.L ^ m₁) * S.L ^ (q.1 : ℕ) ≤ (2 * (m + 1) * S.L ^ S.mM + 2 * S.L ^ m₁) * S.L ^ (q.1 : ℕ) := by
    have e1 : ((c * S.L ^ m₁ * S.L ^ (q.1 : ℕ) : ℕ) : ℤ) = (c : ℤ) * ((S.L ^ (m₁ + (q.1 : ℕ)) : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : (((2 * (m + 1) * S.L ^ S.mM + 2 * S.L ^ m₁) * S.L ^ (q.1 : ℕ) : ℕ) : ℤ) =
        2 * ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) + 2 * ((S.L ^ (m₁ + (q.1 : ℕ)) : ℕ) : ℤ) := by
      push_cast; ring
    have : ((c * S.L ^ m₁ * S.L ^ (q.1 : ℕ) : ℕ) : ℤ) ≤
        (((2 * (m + 1) * S.L ^ S.mM + 2 * S.L ^ m₁) * S.L ^ (q.1 : ℕ) : ℕ) : ℤ) := by
      rw [e1, e2]; linarith
    exact_mod_cast this
  exact Nat.le_of_mul_le_mul_right h' hpos

/-- **The gauge of the cube** (see the module documentation). -/
theorem cube_box_gauge {G : GaugeGroup N} (hG : G.LieInput) (L m₁ : ℕ) (hL3 : 3 ≤ L) (hOdd : Odd L)
    (hSize : 2 ≤ 21 * L * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ (21 * L)) :
    ∃ cB BB : ℝ, 0 < cB ∧ 0 ≤ BB ∧
    ∀ {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      S.L = L → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT → (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      ∀ (U : Config N (SequenceAverages.N0 S)) {t : ℝ}, 0 ≤ t → (∀ μ x, U μ x ∈ G.carrier) →
      ∀ {Z : Set (Site (SequenceAverages.N0 S))}, RetainedBaseFieldBounds (S := S) hG Z U t →
      ∀ {q : Cube (walkSeq S n mw hmw hC) hM hR}, (toDomainsDirichlet _ hM hR hD).InD q → ∀ {r : ℕ}, r ≤ RW →
      ∀ (hw : Odd (S.L ^ (m₁ + (q.1 : ℕ)))),
      (∀ x ∈ (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9)) (cubeHi hM hR q (r + 9))
        (cubeLo_le_hi hM hR q (r + 9))).fineSites (S.L ^ (m₁ + (q.1 : ℕ))) (21 * S.L * S.L ^ (m₁ + (q.1 : ℕ))),
        projZ S x ∈ Z ∩ S.toDomSeq.Ω ((q.1 : ℕ) - 1)) →
      let B := boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9)) (cubeHi hM hR q (r + 9))
        (cubeLo_le_hi hM hR q (r + 9))
      let M' := (Finset.univ.sup B.cells) * S.L ^ m₁
      M' ≤ (2 * RW + 20) * S.L * S.L ^ mw + 2 * S.L ^ m₁ ∧
      ((M' : ℝ) * ((S.L : ℝ) ^ 3 * t) ≤ cB →
        ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
          (∀ x ∈ B.fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0, u x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧
          (∀ μ x, x ∈ B.fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0 →
            x + coverUnit μ ∈ B.fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0 →
            u x * U μ (reduceCover (SequenceAverages.N0 S) x) * (u (x + coverUnit μ))⁻¹ =
              expU (Complex.I • ((eta S.L S.k : ℂ) • A μ x))) ∧
          CoverGaugeBounds (B.fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0) (eta S.L S.k) (sp S.L S.k q.1)
            (BB * M' * ((S.L : ℝ) ^ 3 * t)) A) := by
  obtain ⟨cB, BB, hcB, hBB, hG'⟩ := hBox hL3 hOdd hSize
  refine ⟨cB, BB, hcB, hBB, ?_⟩
  intro S n mw RW hmw hC hM hR ΩD hD hWD hSL hnk hT10 hsz h126 U t ht hUG Z hField q hq r hr hw hZ B M'
  subst hSL
  have hj : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  have hjk : (q.1 : ℕ) ≤ S.k := by omega
  -- the side of the box
  obtain ⟨μ₀, -, hμ₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty B.cells
  have hcell := boxCells_le (S := walkSeq S n mw hmw hC) (q := q) (r + 9) m₁ hw μ₀
  have hM'eq : M' = B.cells μ₀ * S.L ^ m₁ := by simp only [M', hμ₀]
  refine ⟨?_, fun hbudget => ?_⟩
  · rw [hM'eq]
    refine hcell.trans ?_
    change 2 * (r + 9 + 1) * S.L ^ mw + 2 * S.L ^ m₁ ≤ _
    have : 2 * (r + 9 + 1) ≤ (2 * RW + 20) * S.L := by nlinarith [S.Lpos]
    nlinarith [Nat.mul_le_mul_right (S.L ^ mw) this]
  -- the cover bounds
  have hP : ∀ x ∈ B.fineSites (S.L ^ (m₁ + (q.1 : ℕ))) (21 * S.L * S.L ^ (m₁ + (q.1 : ℕ))),
      reduceCover (SequenceAverages.N0 S) x ∈
        Z ∩ S.toDomSeq.Ω ((q.1 : ℕ) - 1) := hZ
  have hLocal := retained_base_cover_field_bounds (S := S) hG ht hField hjk hP
  have hle : ∀ μ, B.cells μ * S.L ^ m₁ ≤ M' := fun μ =>
    Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ μ))
  have hβ : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
  obtain ⟨v, A, hv, hA, hEq, hBounds⟩ := hG' S.k q.1 hjk B M' hle ⟨μ₀, hM'eq.symm⟩
    (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) ((S.L : ℝ) ^ 3 * t) hβ hbudget
    (fun i x _ _ => hUG i _) hLocal.1
    (fun i x hx hx' hSix => hLocal.2 i x hx hx' (fun ν hν => ⟨(hSix ν hν).1.swap, (hSix ν hν).2.swap⟩))
  have hPE : B.fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0 ⊆
      B.fineSites (S.L ^ (m₁ + (q.1 : ℕ))) (21 * S.L * S.L ^ (m₁ + (q.1 : ℕ))) :=
    B.fineSites_mono_margin _ (Nat.zero_le _)
  refine ⟨fun x => (v x)⁻¹, A, fun x hx => G.carrier.inv_mem (hv x (hPE hx)), hA, ?_, hBounds⟩
  intro i x hx hx'
  simpa only [_root_.inv_inv] using hEq i x (hPE hx) (hPE hx')

end WalkFamilies
end CoreLean

end
