module

public import CoreLean.VW3b2
public import CoreLean.VW3c2

@[expose] public section

/-! # `lem:vertex-walks`, terms (c), (d): the moduli of the second entry and of `h_□²λ` at `y`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms (c), (d) (l. 10185–10187). The Hölder quotients of `K` and `ψ` are
given at scale `j` for the pairs at the distance at most `a_j`; the modulus at `y` has the weight `(|x - x'|₁/a_y)^{-β}`
over the pairs of `Δ̃(y)`. Since `a_y ≤ La_j` (`j(y) ≤ j + 1`), `(|x - x'|₁/a_y)^{-β} ≤ L(|x - x'|₁/a_j)^{-β}` for the near
pairs and `(|x - x'|₁/a_y)^{-β} ≤ L` for the far ones, where the difference is at most `(Γ + 1)` times the supremum
(`hold_conv`). For `g = h_□²λ`: `‖g‖ ≤ L²a₀a_yM` on `Δ̃(y)` and its quotients at most `(2¹² + 8C_hL²)a₀a_yM`
(`hsq_pair`: `Ad g(x') - g(x) = h²(x')(Ad λ(x') - λ(x)) + (h²(x') - h²(x))λ(x)`, `pair_of_bonds`, `hsq_lip`).
* `rpow_le_L`, `hold_conv`, `hsq_sup`, `hsq_pair`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma rpow_le_L {L t β : ℝ} (hL : 1 ≤ L) (ht0 : 0 < t) (htL : t ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : t ^ β ≤ L := by
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_one ht0.le h hβ0).trans hL
  · calc t ^ β ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hβ1
      _ = t := Real.rpow_one t
      _ ≤ L := htL

/-- **From the quotients at scale `j` to the modulus at `y`**, when `a_y ≤ La_j`. -/
lemma hold_conv {U : Config N (SequenceAverages.N0 S)} (y : Bp S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {j : ℕ}
    (haB : aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ j) {x x' : Fine} (hne : x ≠ x') (γ : List (Bond (SequenceAverages.N0 S)))
    (Xx Xx' : Mat) {A₀ A₁ Γ : ℝ} (hx : ‖Xx‖ ≤ A₀) (hx' : ‖Xx'‖ ≤ A₀) (hΓ0 : 0 ≤ Γ)
    (hΓ : ‖Ad (U.hol γ) Xx'‖ ≤ Γ * ‖Xx'‖) (hA₁ : 0 ≤ A₁)
    (hh : Blocks.d1 x x' ≤ S.L ^ j →
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) Xx' - Xx‖ ≤ A₁) :
    ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) Xx' - Xx‖ ≤ (S.L : ℝ) * (A₁ + (Γ + 1) * A₀) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have haB0 := aB_pos S y
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
  have hd : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
  have hA₀ : 0 ≤ A₀ := (norm_nonneg _).trans hx
  have hnorm : ‖Ad (U.hol γ) Xx' - Xx‖ ≤ (Γ + 1) * A₀ := by
    calc ‖Ad (U.hol γ) Xx' - Xx‖ ≤ ‖Ad (U.hol γ) Xx'‖ + ‖Xx‖ := norm_sub_le _ _
      _ ≤ Γ * A₀ + A₀ := add_le_add (hΓ.trans (mul_le_mul_of_nonneg_left hx' hΓ0)) hx
      _ = (Γ + 1) * A₀ := by ring
  have hratio : aB S y / (S.L : ℝ) ^ j ≤ S.L := by rw [div_le_iff₀ hLj]; exact haB
  by_cases hnear : Blocks.d1 x x' ≤ S.L ^ j
  · have hsplit : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) =
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (aB S y / (S.L : ℝ) ^ j) ^ β := by
      have e : (Blocks.d1 x x' : ℝ) / aB S y = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) * ((S.L : ℝ) ^ j / aB S y) := by
        field_simp
      have e2 : ((S.L : ℝ) ^ j / aB S y) ^ (-β) = (aB S y / (S.L : ℝ) ^ j) ^ β := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rw [e, Real.mul_rpow (by positivity) (by positivity), e2]
    have hb := rpow_le_L hL1 (div_pos haB0 hLj) hratio hβ0 hβ1
    have h1 := hh hnear
    have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := Real.rpow_nonneg (by positivity) _
    rw [hsplit]
    calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (aB S y / (S.L : ℝ) ^ j) ^ β *
          ‖Ad (U.hol γ) Xx' - Xx‖
        = (aB S y / (S.L : ℝ) ^ j) ^ β *
          (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) Xx' - Xx‖) := by ring
      _ ≤ S.L * A₁ := mul_le_mul hb h1 (mul_nonneg hw (norm_nonneg _)) (by positivity)
      _ ≤ S.L * (A₁ + (Γ + 1) * A₀) := by
          have : 0 ≤ (Γ + 1) * A₀ := by positivity
          nlinarith
  · push_neg at hnear
    have hfar : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) ≤ S.L := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      refine rpow_le_L hL1 (div_pos haB0 hd) ?_ hβ0 hβ1
      have : (S.L : ℝ) ^ j < Blocks.d1 x x' := by exact_mod_cast hnear
      calc aB S y / (Blocks.d1 x x' : ℝ) ≤ aB S y / (S.L : ℝ) ^ j := div_le_div_of_nonneg_left haB0.le hLj this.le
        _ ≤ S.L := hratio
    have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) := Real.rpow_nonneg (by positivity) _
    calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) Xx' - Xx‖ ≤ S.L * ((Γ + 1) * A₀) :=
          mul_le_mul hfar hnorm (norm_nonneg _) (by positivity)
      _ ≤ S.L * (A₁ + (Γ + 1) * A₀) := by nlinarith

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **The supremum of `h_□²λ` on `Δ̃(y)`**: at most `L²a₀a_yM`. -/
lemma hsq_sup (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fine → Mat) (y : Bp S)
    {M : ℝ} (hreg : ∀ z, z ∈ blockTilde y →
      retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y)
    {z : Fine} (hz : z ∈ blockTilde y) :
    ‖hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z‖ ≤
      (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hN, hA⟩ := hreg z hz
  have h1 := blk_field_le U β (fun _ : Fin 1 => u) (bcB S z) (mem_blockOf_bcB z)
  have hspz : 0 < SequenceAverages.a0 S * aB S (bcB S z) := mul_pos ha0 (aB_pos S _)
  have h2 : ‖fun _ : Fin 1 => u z‖ ≤
      SequenceAverages.a0 S * aB S (bcB S z) * retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) := by
    have h3 : (SequenceAverages.a0 S * aB S (bcB S z))⁻¹ * ‖fun _ : Fin 1 => u z‖ ≤
        retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
    rwa [inv_mul_le_iff₀ hspz] at h3
  have h4 : ‖u z‖ ≤ ‖fun _ : Fin 1 => u z‖ := norm_le_pi_norm (fun _ : Fin 1 => u z) 0
  have hN0 : 0 ≤ retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) := field_nonneg U β _ _
  have hval : ‖hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z‖ ≤ ‖u z‖ := by
    change ‖((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • u z)‖ ≤ _
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h5 := hWDir_abs_le hD (q := q) z
    have h6 := abs_nonneg (hWDir S hM hR hD q z)
    calc |hWDir S hM hR hD q z| * (|hWDir S hM hR hD q z| * ‖u z‖) ≤ 1 * (1 * ‖u z‖) := by gcongr
      _ = ‖u z‖ := by ring
  calc _ ≤ ‖u z‖ := hval
    _ ≤ SequenceAverages.a0 S * aB S (bcB S z) * retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) := h4.trans h2
    _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * aB S y) * M := by
        have hb0 : 0 ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * aB S y) :=
          mul_nonneg ha0.le (mul_nonneg (by positivity) (aB_pos S y).le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA ha0.le) hN hN0 hb0
    _ = (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by ring

/-- **The quotients of `h_□²λ` on `Δ̃(y)`**: at most `(2¹² + 8C_hL²)a₀a_yM`. -/
lemma hsq_pair (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (u : Fine → Mat) (y : Bp S) (hV : VectorBlockTransports S U y 2) {M : ℝ} (hM0 : 0 ≤ M)
    (hreg : ∀ z, z ∈ blockTilde y →
      retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y)
    {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hx : x ∈ blockTilde y) (hx' : x' ∈ blockTilde y)
    (hne : x ≠ x') (hγ : IsShortest x x' γ) :
    ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
      ‖Ad (U.hol γ) (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) x') -
        hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) x‖ ≤
      (2 ^ 12 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM) * (S.L : ℝ) ^ 2) *
        (SequenceAverages.a0 S * aB S y) * M := by
  have ha0 := SequenceAverages.a0_pos S
  have haB := aB_pos S y
  set Ch := 6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM with hCh
  have hCh0 : 0 ≤ Ch := by
    have := three_le_Cpu S.L
    positivity
  set h := hWDir S hM hR hD q
  have hd1 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
  set r := (Blocks.d1 x x' : ℝ) / aB S y with hr
  have hr0 : 0 < r := div_pos hd1 haB
  have hr8 : r ≤ 8 := by
    change Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 at hx
    change Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 at hx'
    rw [hr, div_le_iff₀ haB]
    have h4 := d1_le_four_dinf' x x'
    have ht := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm y.1 x'] at ht
    have : Blocks.d1 x x' ≤ 8 * S.L ^ S.toDomSeq.sc y.1 := by omega
    have : (Blocks.d1 x x' : ℝ) ≤ 8 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast this
    exact this
  have hlip := hsq_lip hD hRM3 q y hx hx'
  have hpair := pair_of_bonds hLT y hV hβ0 hβ1 u (M := 2 * M) (fun b hbs hbp =>
    bond_field_le U β u y hV b hbs fun z hz => by
      rcases hz with rfl | rfl
      · exact (hreg _ hbs).1
      · exact (hreg _ hbp).1) hx hx' hne hγ
  have hux : ‖u x‖ ≤ (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by
    obtain ⟨hN, hA⟩ := hreg x hx
    have h1 := blk_field_le U β (fun _ : Fin 1 => u) (bcB S x) (mem_blockOf_bcB x)
    have hspz : 0 < SequenceAverages.a0 S * aB S (bcB S x) := mul_pos ha0 (aB_pos S _)
    have h2 : ‖fun _ : Fin 1 => u x‖ ≤
        SequenceAverages.a0 S * aB S (bcB S x) * retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S x) := by
      have h3 : (SequenceAverages.a0 S * aB S (bcB S x))⁻¹ * ‖fun _ : Fin 1 => u x‖ ≤
          retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S x) :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
      rwa [inv_mul_le_iff₀ hspz] at h3
    have h4 : ‖u x‖ ≤ ‖fun _ : Fin 1 => u x‖ := norm_le_pi_norm (fun _ : Fin 1 => u x) 0
    have hN0 : 0 ≤ retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S x) := field_nonneg U β _ _
    calc ‖u x‖ ≤ SequenceAverages.a0 S * aB S (bcB S x) *
          retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S x) := h4.trans h2
      _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * aB S y) * M := by gcongr
      _ = (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by ring
  have happ : ∀ z, hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z =
      ((h z : ℝ) : ℂ) • (((h z : ℝ) : ℂ) • u z) := fun _ => rfl
  have hdec : Ad (U.hol γ) (((h x' : ℝ) : ℂ) • (((h x' : ℝ) : ℂ) • u x')) - ((h x : ℝ) : ℂ) • (((h x : ℝ) : ℂ) • u x) =
      (((h x' ^ 2 : ℝ)) : ℂ) • (Ad (U.hol γ) (u x') - u x) + (((h x' ^ 2 - h x ^ 2 : ℝ)) : ℂ) • u x := by
    rw [Ad_smul, Ad_smul, smul_smul, smul_smul, smul_sub]
    push_cast
    rw [sub_smul, sq, sq]
    abel
  rw [happ, happ, hdec]
  have hh1 : h x' ^ 2 ≤ 1 := by
    have := hWDir_abs_le hD (q := q) x'
    nlinarith [abs_nonneg (h x'), sq_abs (h x')]
  have hw : 0 ≤ r ^ (-β) := Real.rpow_nonneg hr0.le _
  have hr8' := rpow_ratio_le hr0 hr8 hβ0 hβ1
  have hn1 : r ^ (-β) * ‖(((h x' ^ 2 : ℝ)) : ℂ) • (Ad (U.hol γ) (u x') - u x)‖ ≤
      2 ^ 11 * (SequenceAverages.a0 S * aB S y) * (2 * M) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc r ^ (-β) * (h x' ^ 2 * ‖Ad (U.hol γ) (u x') - u x‖) =
          h x' ^ 2 * (r ^ (-β) * ‖Ad (U.hol γ) (u x') - u x‖) := by ring
      _ ≤ 1 * (2 ^ 11 * (SequenceAverages.a0 S * aB S y) * (2 * M)) :=
          mul_le_mul hh1 hpair (mul_nonneg hw (norm_nonneg _)) zero_le_one
      _ = _ := one_mul _
  have hn2 : r ^ (-β) * ‖(((h x' ^ 2 - h x ^ 2 : ℝ)) : ℂ) • u x‖ ≤
      8 * Ch * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc r ^ (-β) * (|h x' ^ 2 - h x ^ 2| * ‖u x‖) ≤ r ^ (-β) * (Ch * r * ‖u x‖) := by
          gcongr
      _ = Ch * (r ^ (-β) * r) * ‖u x‖ := by ring
      _ ≤ Ch * 8 * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M) := by gcongr
      _ = 8 * Ch * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M) := by ring
  calc r ^ (-β) * ‖(((h x' ^ 2 : ℝ)) : ℂ) • (Ad (U.hol γ) (u x') - u x) + (((h x' ^ 2 - h x ^ 2 : ℝ)) : ℂ) • u x‖
      ≤ r ^ (-β) * ‖(((h x' ^ 2 : ℝ)) : ℂ) • (Ad (U.hol γ) (u x') - u x)‖ +
          r ^ (-β) * ‖(((h x' ^ 2 - h x ^ 2 : ℝ)) : ℂ) • u x‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ ≤ 2 ^ 11 * (SequenceAverages.a0 S * aB S y) * (2 * M) +
          8 * Ch * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M) := add_le_add hn1 hn2
    _ = (2 ^ 12 + 8 * Ch * (S.L : ℝ) ^ 2) * (SequenceAverages.a0 S * aB S y) * M := by ring

end WalkFamilies
end CoreLean

end
