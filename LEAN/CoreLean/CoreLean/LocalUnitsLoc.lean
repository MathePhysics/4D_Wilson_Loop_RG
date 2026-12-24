module

public import CoreLean.LocalUnitsVFamily

@[expose] public section

/-! # `lem:local-units`(iii): the locality of the units in the pair

BALABAN_CORE.tex, l. 10044: "The terms depend on the pair on `□̃⁵ ⊂ □̃⁹`, through the transports of `𝐔` and the operators
of the local sequence of `□`, whose Dirichlet domain lies in `□̃⁵`."

* `nearD_cubeDir_mem`: the sites within `|·|_∞ ≤ 2` of `nearD D_□` lie in `□̃⁵` (`near_mem_tcube`);
* `vectorCubeGreen_loc`: `G_□` reads `𝐔` on the bonds of `□̃⁵` (`cube_small_field_operators_agree`);
* `HL_fSource_loc`: `h_□f_𝔰` reads `𝐔` at the bonds at the sites where `h_□ ≠ 0`, which lie in `□̃⁴`;
* `unitU_loc`: `𝒰_□` reads `𝐔` on the bonds of `□̃⁹`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
include hme heM in
/-- **The sites near the Dirichlet domain of the cube lie in `□̃⁵`**: if `x ∈ nearD D_□` and `|x' − x|_∞ ≤ 2`, then
`x' ∈ □̃⁵` (`D_□ = ef⁻¹(Ω_D ∩ {dist ≤ ρ₀})`, `near_mem_tcube`). -/
lemma nearD_cubeDir_mem {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (T : SeqDom)
    {x x' : Site (SequenceAverages.N0 S)}
    (hx : x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q)) (hxx : Blocks.dinf x' x ≤ 2) :
    x' ∈ enl q 5 := by
  obtain ⟨y, hy, hxy⟩ := hx
  have hy' : y ∈ cubeDir (S := S) hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) := by
    rw [scalarCubeDir_eq hM hR hme heM hD hq] at hy
    exact hy.2
  exact near_mem_tcube hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) ⟨y, hy', hxy⟩ hxx

include hme heM in
/-- **`G_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma vectorCubeGreen_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hRMT : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    vectorCubeGreen hM hR hme heM hD hG U q = vectorCubeGreen hM hR hme heM hD hG U' q := by
  rw [vectorCubeGreen_eq_GsD hM hR hme heM hD hG U hq hm, vectorCubeGreen_eq_GsD hM hR hme heM hD hG U' hq hm]
  have hNear : ∀ i (x : Site (SequenceAverages.N0 S)), x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q) →
      U i x = U' i x := by
    intro i x hx
    refine hUU i x (nearD_cubeDir_mem hme heM hD hq S hx (by rw [dinf_self'']; omega))
      (nearD_cubeDir_mem hme heM hD hq S hx ?_)
    have h := dinf_add_unit x i
    omega
  exact (cube_small_field_operators_agree (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
    hG (scalarCubeDir (S := S) hM hR hme heM hD q) U U' hRMT hnT hWideD hNear).vector

/-- **`h_□f_𝔰` reads `𝐔` at the bonds of `□̃⁴`**: at a site where `h_□ ≠ 0` the current reads the links at the site and
at the backward neighbours. -/
lemma HL_fSource_loc (q : Cube S hM hR) (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 4 → x + unit _ μ ∈ enl q 4 → U μ x = U' μ x)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) (fSource U s) = HL (hWDir S hM hR hD q) (fSource U' s) := by
  have hs := sM_pos (S := S) q.1
  obtain ⟨K, ψ, p⟩ := s
  rw [fSource_eq, fSource_eq]
  funext μ x
  show ((hWDir S hM hR hD q x : ℝ) : ℂ) • landauDivergenceCurrent U K ψ p μ x =
    ((hWDir S hM hR hD q x : ℝ) : ℂ) • landauDivergenceCurrent U' K ψ p μ x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  have hin : ∀ w, Blocks.dinf w x ≤ 1 → w ∈ enl q 4 := fun w hw => by
    have h := near_of_h_ne hD h0 hw
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hx : x ∈ enl q 4 := hin x (by rw [dinf_self'']; omega)
  have hxm : ∀ ν, x - unit _ ν ∈ enl q 4 := fun ν => hin _ (by
    have h := dinf_add_unit (x - unit _ ν) ν
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    exact h)
  have h1 : U μ x = U' μ x := hUU μ x hx (hin _ (dinf_add_unit x μ))
  have h2 : ∀ ν, U.val ⟨x, ν, false⟩ = U'.val ⟨x, ν, false⟩ := fun ν => by
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [hUU ν (x - unit _ ν) (hxm ν) (by rw [sub_add_cancel]; exact hx)]
  simp only [landauDivergenceCurrent, Pi.add_apply, Ds2, D0, Dfw, Dbw, h1, h2]

include hme heM in
/-- **(W2), locality of `𝒰_□`**: `𝒰_□` reads `𝐔` on the bonds of `□̃⁹`. -/
theorem unitU_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hRMT : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → U μ x = U' μ x) :
    unitU (hD := hD) hme heM hG q U = unitU (hD := hD) hme heM hG q U' := by
  have hs := sM_pos (S := S) q.1
  have h59 : ∀ x, x ∈ enl q 5 → x ∈ enl q 9 := fun x hx => by
    have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := hx
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast at h ⊢
    linarith
  have h49 : ∀ x, x ∈ enl q 4 → x ∈ enl q 9 := fun x hx => by
    have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hx
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast at h ⊢
    linarith
  have hG' := vectorCubeGreen_loc hme heM hD hG hq hm hRMT hnT hWideD U U'
    (fun μ x hx hx' => hUU μ x (h59 x hx) (h59 _ hx'))
  refine LinearMap.ext fun s => ?_
  have hF := HL_fSource_loc hD q U U' (fun μ x hx hx' => hUU μ x (h49 x hx) (h49 _ hx')) s
  show HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (fSource U s))) =
    HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U' q (HL (hWDir S hM hR hD q) (fSource U' s)))
  rw [hG', hF]

end WalkFamilies
end CoreLean

end
