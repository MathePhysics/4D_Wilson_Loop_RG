module

public import CoreLean.TW15
public import CoreLean.WalkTA5

@[expose] public section

/-! # `lem:transposed-walks`(iii): the norms of `(0, ψ, 0)` and the term `h_□²f`

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii), the operator (e) (l. 10151). The block norm of a source in
divergence form `(0, ψ, 0)` is `(a₀a_y)^{-1}(‖ψ‖_{∞,Δ̃(y)} + [ψ]_{β;y})` (`divKind_psi_eq`), and it is subadditive
(`divKind_psi_add_le`, `divKind_psi_sub_le`). For `h_□²f`: `‖h_□²f‖_{∞,Δ̃(y)} ≤ ‖f‖_{∞,Δ̃(y)}` and
`[h_□²f]_{β;y} ≤ [f]_{β;y} + 8C_h‖f‖_{∞,Δ̃(y)}`, because
`Ad_{𝐔(γ)}(h_□²f)(x') - (h_□²f)(x) = h_□²(x')(Ad_{𝐔(γ)}f(x') - f(x)) + (h_□²(x') - h_□²(x))f(x)`, with
`|h_□²(x') - h_□²(x)| ≤ C_h|x - x'|₁/a_y` (`hsq_lip`) and `|x - x'|₁/a_y ≤ 8` on `Δ̃(y)`; so
`[(0, h_□²f, 0)]_y ≤ (2 + 8C_h)[s]_y` for every source `s` in divergence form with `0`-form component `f`
(`hsq_divKind`).
* `divKind_psi_eq`, `supSet_add_le1`, `supSet_sub_le1`, `localHolder_add_le1`, `localHolder_sub_le1`,
  `divKind_psi_add_le`, `divKind_psi_sub_le`, `rpow_ratio_le`, `hsq_divKind`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The block norm of `(0, ψ, 0)`.** -/
lemma divKind_psi_eq (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (ψ : Fine → Mat) (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ,
      (0 : Form1 N (SequenceAverages.N0 S))) y =
      (SequenceAverages.a0 S * aB S y)⁻¹ *
        (supSet (fun _ : Unit => ψ) (blockTilde y) + localHolder U β (fun _ : Unit => ψ) y) := by
  have h1 : supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) = 0 :=
    le_antisymm (supSet_zero (ι := Fin 4) _) (supSet_nonneg' _ _)
  have h2 : supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) = 0 :=
    le_antisymm (supSet_zero (ι := Fin 4 × Fin 4) _) (supSet_nonneg' _ _)
  have h3 : localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y = 0 :=
    le_antisymm (localHolder_zero U β (ι := Fin 4 × Fin 4) y) (localHolder_nonneg _ _ _ _)
  change supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) +
    (SequenceAverages.a0 S * aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y +
        supSet (fun _ : Unit => ψ) (blockTilde y) + localHolder U β (fun _ : Unit => ψ) y) = _
  rw [h1, h2, h3]
  ring

lemma supSet_add_le1 (ψ₁ ψ₂ : Fine → Mat) (X : Set Fine) :
    supSet (fun _ : Unit => ψ₁ + ψ₂) X ≤ supSet (fun _ : Unit => ψ₁) X + supSet (fun _ : Unit => ψ₂) X := by
  have h0 := add_nonneg (supSet_nonneg' (fun _ : Unit => ψ₁) X) (supSet_nonneg' (fun _ : Unit => ψ₂) X)
  refine supSet_le _ _ h0 fun x hx => (pi_norm_le_iff_of_nonneg h0).2 fun _ => ?_
  rw [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (le_supSet (fun _ : Unit => ψ₁) X () hx)
    (le_supSet (fun _ : Unit => ψ₂) X () hx))

lemma supSet_sub_le1 (ψ₁ ψ₂ : Fine → Mat) (X : Set Fine) :
    supSet (fun _ : Unit => ψ₁ - ψ₂) X ≤ supSet (fun _ : Unit => ψ₁) X + supSet (fun _ : Unit => ψ₂) X := by
  have h0 := add_nonneg (supSet_nonneg' (fun _ : Unit => ψ₁) X) (supSet_nonneg' (fun _ : Unit => ψ₂) X)
  refine supSet_le _ _ h0 fun x hx => (pi_norm_le_iff_of_nonneg h0).2 fun _ => ?_
  rw [Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (le_supSet (fun _ : Unit => ψ₁) X () hx)
    (le_supSet (fun _ : Unit => ψ₂) X () hx))

lemma localHolder_add_le1 (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (ψ₁ ψ₂ : Fine → Mat) (y : Bp S) :
    localHolder U β (fun _ : Unit => ψ₁ + ψ₂) y ≤
      localHolder U β (fun _ : Unit => ψ₁) y + localHolder U β (fun _ : Unit => ψ₂) y := by
  refine Real.sSup_le ?_ (add_nonneg (localHolder_nonneg _ _ _ _) (localHolder_nonneg _ _ _ _))
  rintro t ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
  have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
  have h1 : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (ψ₁ x') - ψ₁ x‖ ≤
      localHolder U β (fun _ : Unit => ψ₁) y :=
    le_csSup (localHolder_set_finite U β (fun _ : Unit => ψ₁) y).bddAbove ⟨(), x, x', γ, hx, hx', hne, hγ, rfl⟩
  have h2 : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (ψ₂ x') - ψ₂ x‖ ≤
      localHolder U β (fun _ : Unit => ψ₂) y :=
    le_csSup (localHolder_set_finite U β (fun _ : Unit => ψ₂) y).bddAbove ⟨(), x, x', γ, hx, hx', hne, hγ, rfl⟩
  have he : Ad (U.hol γ) ((ψ₁ + ψ₂) x') - (ψ₁ + ψ₂) x =
      (Ad (U.hol γ) (ψ₁ x') - ψ₁ x) + (Ad (U.hol γ) (ψ₂ x') - ψ₂ x) := by
    rw [Pi.add_apply, Pi.add_apply, Ad_add]; abel
  change ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) ((ψ₁ + ψ₂) x') - (ψ₁ + ψ₂) x‖ ≤ _
  rw [he]
  calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
        ‖(Ad (U.hol γ) (ψ₁ x') - ψ₁ x) + (Ad (U.hol γ) (ψ₂ x') - ψ₂ x)‖
      ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
        (‖Ad (U.hol γ) (ψ₁ x') - ψ₁ x‖ + ‖Ad (U.hol γ) (ψ₂ x') - ψ₂ x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2

lemma localHolder_sub_le1 (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (ψ₁ ψ₂ : Fine → Mat) (y : Bp S) :
    localHolder U β (fun _ : Unit => ψ₁ - ψ₂) y ≤
      localHolder U β (fun _ : Unit => ψ₁) y + localHolder U β (fun _ : Unit => ψ₂) y := by
  refine Real.sSup_le ?_ (add_nonneg (localHolder_nonneg _ _ _ _) (localHolder_nonneg _ _ _ _))
  rintro t ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
  have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
  have h1 : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (ψ₁ x') - ψ₁ x‖ ≤
      localHolder U β (fun _ : Unit => ψ₁) y :=
    le_csSup (localHolder_set_finite U β (fun _ : Unit => ψ₁) y).bddAbove ⟨(), x, x', γ, hx, hx', hne, hγ, rfl⟩
  have h2 : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (ψ₂ x') - ψ₂ x‖ ≤
      localHolder U β (fun _ : Unit => ψ₂) y :=
    le_csSup (localHolder_set_finite U β (fun _ : Unit => ψ₂) y).bddAbove ⟨(), x, x', γ, hx, hx', hne, hγ, rfl⟩
  have he : Ad (U.hol γ) ((ψ₁ - ψ₂) x') - (ψ₁ - ψ₂) x =
      (Ad (U.hol γ) (ψ₁ x') - ψ₁ x) - (Ad (U.hol γ) (ψ₂ x') - ψ₂ x) := by
    rw [Pi.sub_apply, Pi.sub_apply, Ad_sub]; abel
  change ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) ((ψ₁ - ψ₂) x') - (ψ₁ - ψ₂) x‖ ≤ _
  rw [he]
  calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
        ‖(Ad (U.hol γ) (ψ₁ x') - ψ₁ x) - (Ad (U.hol γ) (ψ₂ x') - ψ₂ x)‖
      ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
        (‖Ad (U.hol γ) (ψ₁ x') - ψ₁ x‖ + ‖Ad (U.hol γ) (ψ₂ x') - ψ₂ x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
    _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2

/-- **Subadditivity** of the block norm of `(0, ψ, 0)`. -/
lemma divKind_psi_add_le (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (ψ₁ ψ₂ : Fine → Mat) (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ₁ + ψ₂,
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ₁,
      (0 : Form1 N (SequenceAverages.N0 S))) y +
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ₂,
      (0 : Form1 N (SequenceAverages.N0 S))) y := by
  rw [divKind_psi_eq, divKind_psi_eq, divKind_psi_eq, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le)
  have := supSet_add_le1 ψ₁ ψ₂ (blockTilde y)
  have := localHolder_add_le1 U β ψ₁ ψ₂ y
  linarith

lemma divKind_psi_sub_le (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (ψ₁ ψ₂ : Fine → Mat) (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ₁ - ψ₂,
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ₁,
      (0 : Form1 N (SequenceAverages.N0 S))) y +
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ₂,
      (0 : Form1 N (SequenceAverages.N0 S))) y := by
  rw [divKind_psi_eq, divKind_psi_eq, divKind_psi_eq, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le)
  have := supSet_sub_le1 ψ₁ ψ₂ (blockTilde y)
  have := localHolder_sub_le1 U β ψ₁ ψ₂ y
  linarith

/-- `t^{-β}t ≤ 8` for `0 < t ≤ 8` and `0 ≤ β ≤ 1`. -/
lemma rpow_ratio_le {t β : ℝ} (ht0 : 0 < t) (ht8 : t ≤ 8) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    t ^ (-β) * t ≤ 8 := by
  have he : t ^ (-β) * t = t ^ (1 - β) := by
    rw [Real.rpow_sub ht0, Real.rpow_one, Real.rpow_neg ht0.le]; ring
  rw [he]
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_one ht0.le h (by linarith)).trans (by norm_num)
  · calc t ^ (1 - β) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      _ = t := Real.rpow_one t
      _ ≤ 8 := ht8

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

/-- **The term `h_□²f`** (`lem:transposed-walks`(iii)(e)): `[(0, h_□²f, 0)]_y ≤ (2 + 8C_h)[s]_y` with
`C_h = 6C_{pu}L⁵/M_w` for every source `s` in divergence form with `0`-form component `f`. -/
theorem hsq_divKind (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (U : Config N (SequenceAverages.N0 S))
    (q : Cube S hM hR) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
      hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q s.2.1),
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * (divKind (N := N) (S := S) β).blk U s y := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (divKind (N := N) (S := S) β).blk U s y := ⟨_, rfl⟩
  rw [← hMdef]
  have hM0 : 0 ≤ M := hMdef ▸ divKind_blk_nonneg β U s y
  have hparts := divKind_parts β U s y (M := M) hMdef.ge
  set a := SequenceAverages.a0 S * aB S y with ha
  have hapos : 0 < a := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  set Ch := 6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM with hCh
  have hCh0 : 0 ≤ Ch := by
    have := three_le_Cpu S.L
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    positivity
  set f := s.2.1
  set h := hWDir S hM hR hD q
  have happ : ∀ x, hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) x =
      ((h x : ℝ) : ℂ) • (((h x : ℝ) : ℂ) • f x) := fun _ => rfl
  have hval : ∀ x, ‖hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) x‖ ≤ ‖f x‖ := by
    intro x
    rw [happ, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hWDir_abs_le hD (q := q) x
    have h2 := abs_nonneg (h x)
    calc |h x| * (|h x| * ‖f x‖) ≤ 1 * (1 * ‖f x‖) := by gcongr
      _ = ‖f x‖ := by ring
  -- the supremum
  have hS : supSet (fun _ : Unit => hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f)) (blockTilde y) ≤
      a * M :=
    supSet_le _ _ (mul_nonneg hapos.le hM0) fun x hx =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg hapos.le hM0)).2 fun _ => (hval x).trans (hparts.2.2.1 x hx)
  -- the Hölder modulus
  have hH : localHolder U β (fun _ : Unit => hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f)) y ≤
      a * M * (1 + 8 * Ch) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨-, x, x', γ, hx, hx', hne, hγ, rfl⟩
    have hd1 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
    set r := (Blocks.d1 x x' : ℝ) / aB S y with hr
    have hr0 : 0 < r := div_pos hd1 (aB_pos S y)
    have hr8 : r ≤ 8 := by
      rw [hr, div_le_iff₀ (aB_pos S y)]
      have h4 := d1_le_four_dinf' x x'
      have ht := Blocks.dinf_triangle x y.1 x'
      have hx1 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
      have hx2 : Blocks.dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1 := by rw [Blocks.dinf_comm]; exact hx'
      have : Blocks.d1 x x' ≤ 8 * S.L ^ S.toDomSeq.sc y.1 := by omega
      have : (Blocks.d1 x x' : ℝ) ≤ 8 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast this
      exact this
    have hlip := hsq_lip hD hRM3 q y hx hx'
    have hf1 := hparts.2.2.1 x hx
    have hfH := hparts.2.2.2.2 x x' γ hx hx' hne hγ
    have hh1 : |h x'| ≤ 1 := hWDir_abs_le hD x'
    -- the decomposition of the difference
    have hdec : Ad (U.hol γ) (((h x' : ℝ) : ℂ) • (((h x' : ℝ) : ℂ) • f x')) - ((h x : ℝ) : ℂ) • (((h x : ℝ) : ℂ) • f x) =
        (((h x' ^ 2 : ℝ)) : ℂ) • (Ad (U.hol γ) (f x') - f x) + (((h x' ^ 2 - h x ^ 2 : ℝ)) : ℂ) • f x := by
      rw [Ad_smul, Ad_smul, smul_smul, smul_smul, smul_sub]
      push_cast
      rw [sub_smul, sq, sq]
      abel
    change r ^ (-β) * ‖Ad (U.hol γ) (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) x') -
      hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) x‖ ≤ _
    rw [happ, happ, hdec]
    have hnorm : ‖(((h x' ^ 2 : ℝ)) : ℂ) • (Ad (U.hol γ) (f x') - f x) + (((h x' ^ 2 - h x ^ 2 : ℝ)) : ℂ) • f x‖ ≤
        r ^ β * (a * M) + Ch * r * (a * M) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have : h x' ^ 2 ≤ 1 := by nlinarith [abs_nonneg (h x'), sq_abs (h x')]
        calc h x' ^ 2 * ‖Ad (U.hol γ) (f x') - f x‖ ≤ 1 * (r ^ β * (a * M)) :=
              mul_le_mul this hfH (norm_nonneg _) zero_le_one
          _ = r ^ β * (a * M) := one_mul _
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hlip hf1 (norm_nonneg _) (mul_nonneg hCh0 hr0.le)
    have hw : 0 ≤ r ^ (-β) := Real.rpow_nonneg hr0.le _
    have hrr : r ^ (-β) * r ^ β = 1 := by
      rw [Real.rpow_neg hr0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr0 _).ne']
    have hr8' := rpow_ratio_le hr0 hr8 hβ0 hβ1
    calc r ^ (-β) * ‖(((h x' ^ 2 : ℝ)) : ℂ) • (Ad (U.hol γ) (f x') - f x) +
          (((h x' ^ 2 - h x ^ 2 : ℝ)) : ℂ) • f x‖
        ≤ r ^ (-β) * (r ^ β * (a * M) + Ch * r * (a * M)) := mul_le_mul_of_nonneg_left hnorm hw
      _ = (r ^ (-β) * r ^ β) * (a * M) + Ch * (r ^ (-β) * r) * (a * M) := by ring
      _ ≤ 1 * (a * M) + Ch * 8 * (a * M) := by
          rw [hrr]
          gcongr
      _ = a * M * (1 + 8 * Ch) := by ring
  rw [divKind_psi_eq]
  calc a⁻¹ * (supSet (fun _ : Unit => hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f)) (blockTilde y) +
        localHolder U β (fun _ : Unit => hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f)) y)
      ≤ a⁻¹ * (a * M + a * M * (1 + 8 * Ch)) :=
        mul_le_mul_of_nonneg_left (add_le_add hS hH) (inv_nonneg.2 hapos.le)
    _ = (2 + 8 * Ch) * M := by field_simp; ring

end CoreLean.WalkFamilies
