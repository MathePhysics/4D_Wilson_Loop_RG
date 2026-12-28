module

public import CoreLean.VW3c3

@[expose] public section

/-! # `lem:vertex-walks`, terms (c), (d): the commutator pieces `c[X, h_□²λ]`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms (c), (d) (l. 10185–10187): "a commutator is at most twice the
product of the norms, and its modulus at most twice the modulus of `K` or `ψ` times the supremum of `h_□²λ` plus twice
the supremum of `K` or `ψ` times the modulus of `h_□²λ`; with the sizes of `K` and `ψ` the first two components
contribute at most `8(L + 2 + 2C_h)L³γa_j^{-2}sup N_{y'}(λ)`". Here, for a component family `X` of the second entry with
`a_j²‖X‖ ≤ γ` on `Δ̃(y)` and `a_j²(|x - x'|₁/a_j)^{-β}‖Ad X(x') - X(x)‖ ≤ γ` for the near pairs, at a configuration with
the transports of `VectorBlockTransports` at `y` and `a_y ≤ La_j`: the supremum plus the modulus of `c[X, h_□²λ]` on
`Δ̃(y)` is at most `‖c‖K_c(γ/a_j²)a₀a_yM` (`comm_bound`), with `K_c = 2L² + 2(258·2⁸L³ + 2¹² + 8C_hL²)`
(`hold_conv` with `Γ = 2⁸` from `ball_transport`, `hsq_sup`, `hsq_pair`, `brk_parts`).
* `commK`, `comm_bound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The constant of the commutator pieces. -/
def commK (S : SeqDom) : ℝ :=
  2 * (S.L : ℝ) ^ 2 + 2 * (258 * 2 ^ 8 * (S.L : ℝ) ^ 3 + 2 ^ 12 +
    8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM) * (S.L : ℝ) ^ 2)

/-- **The commutator pieces** on `Δ̃(y)`. -/
theorem comm_bound (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : Cube S hM hR) (V : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (u : Fine → Mat) (y : Bp S) (hV : VectorBlockTransports S V y 2) {M : ℝ} (hM0 : 0 ≤ M)
    (hreg : ∀ z, z ∈ blockTilde y →
      retainedBlockNorm V β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y)
    (haB : aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ))
    {ι : Type*} [Fintype ι] (c : ℂ) (X : ι → Fine → Mat) {γ : ℝ} (hγ : 0 ≤ γ)
    (hX0 : ∀ i, ∀ z ∈ blockTilde y, sp S.L S.k q.1 ^ 2 * ‖X i z‖ ≤ γ)
    (hX1 : ∀ i (x x' : Fine) (π : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y →
      x ≠ x' → IsShortest x x' π → Blocks.d1 x x' ≤ S.L ^ (q.1 : ℕ) →
      sp S.L S.k q.1 ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (q.1 : ℕ)) ^ (-β) *
        ‖Ad (V.hol π) (X i x') - X i x‖) ≤ γ) :
    supSet (fun i z => c • brk (X i z) (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z))
        (blockTilde y) +
      localHolder V β (fun i z => c • brk (X i z) (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z)) y ≤
      ‖c‖ * commK S * (γ / sp S.L S.k q.1 ^ 2) * (SequenceAverages.a0 S * aB S y) * M := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have haB0 := aB_pos S y
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hsp2 : 0 < sp S.L S.k q.1 ^ 2 := by positivity
  set A := γ / sp S.L S.k q.1 ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set vb := SequenceAverages.a0 S * aB S y with hvb
  have hvb0 : 0 < vb := mul_pos ha0 haB0
  set Ch := 6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM with hCh
  have hCh0 : 0 ≤ Ch := by
    have := three_le_Cpu S.L
    positivity
  have hT := ball_transport hLT y hV
  set g := hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) with hg
  have hparts := brk_parts V y (β := β) c X g (X₀ := A) (X₁ := (S.L : ℝ) * (A + (2 ^ 8 + 1) * A))
    (g₀ := (S.L : ℝ) ^ 2 * vb * M) (g₁ := (2 ^ 12 + 8 * Ch * (S.L : ℝ) ^ 2) * vb * M) (Γ := 2 ^ 8)
    hA0 (by positivity) (by positivity) (by positivity) (by norm_num)
    (fun i z hz => by rw [hA, le_div_iff₀ hsp2, mul_comm]; exact hX0 i z hz)
    (fun z hz => hsq_sup hD q V β u y hreg hz)
    (fun i x x' π hx hx' hne hπ => by
      have hxA : ‖X i x‖ ≤ A := by rw [hA, le_div_iff₀ hsp2, mul_comm]; exact hX0 i x hx
      have hx'A : ‖X i x'‖ ≤ A := by rw [hA, le_div_iff₀ hsp2, mul_comm]; exact hX0 i x' hx'
      refine hold_conv y hβ0 hβ1 haB hne π (X i x) (X i x') hxA hx'A (by norm_num) (hT x x' π hx hx' hπ _) hA0
        fun hd => ?_
      have := hX1 i x x' π hx hx' hne hπ hd
      rw [hA, le_div_iff₀ hsp2]
      linarith)
    (fun x x' π hx hx' hne hπ => hsq_pair hD hLT hRM3 q V hβ0 hβ1 u y hV hM0 hreg hx hx' hne hπ)
    (fun x x' π hx hx' hπ Z => hT x x' π hx hx' hπ Z)
  have e : ‖c‖ * (2 * A * ((S.L : ℝ) ^ 2 * vb * M)) +
      ‖c‖ * (2 * ((S.L : ℝ) * (A + (2 ^ 8 + 1) * A) * (2 ^ 8 * ((S.L : ℝ) ^ 2 * vb * M)) +
        A * ((2 ^ 12 + 8 * Ch * (S.L : ℝ) ^ 2) * vb * M))) =
      ‖c‖ * commK S * A * vb * M := by
    simp only [commK, ← hCh]
    ring
  rw [← e]
  exact add_le_add hparts.1 hparts.2

end WalkFamilies
end CoreLean

end
