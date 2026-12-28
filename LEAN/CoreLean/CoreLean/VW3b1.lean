module

public import CoreLean.SupW2
public import CoreLean.TW16
public import CoreLean.VW3a

@[expose] public section

/-! # `lem:vertex-walks`, terms of one cube: the Hölder modulus of a field from its differences

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (a) (l. 10184): `[𝒞_□u]_y ≤ (L + 2 + 2C_h)sup N_{y'}(u)`,
"since `‖u‖ ≤ La_jN_{y'}(u)` on the blocks `Δ(y')` and the modulus of `h²_□u` at scale `j` is at most `a_j` times the
supremum of `∇_𝐔(h²_□u)`". Here at a configuration whose transports along the paths of length at most `L^{j(y)}`
starting in `Δ̃(y)` move no matrix by more than the factor `2` (`VectorBlockTransports`):
* `prefix_transport`: the initial segments of a shortest path in `Δ̃(y)` move no matrix by more than `2⁸` (`hol_chunks`);
* `holder_of_bonds`: if every bond with both ends in `Δ̃(y)` carries a difference `‖Ad_{𝐔(b)}g(b⁺) - g(b⁻)‖ ≤ a₀M`, then
  `[g]_{β;y} ≤ 2¹¹a₀a_yM` (`telescope_le`, `|x - x'|₁ ≤ 8a_y` on `Δ̃(y)`);
* `bond_field_le`: for a field `u` the difference along a bond with both ends in `Δ̃(y)` is at most `2a₀` times the
  field norms `N` of the blocks of its two ends (forward differences `Dfw_pt_le_field`; a backward bond is the inverse of a
  forward one, transported once);
* `divKind_field_le`: `[(0, u, 0)]_y ≤ (L² + 2¹²)M` when `N_{y'}(u) ≤ M` and `a_{y'} ≤ L²a_y` for the blocks `Δ(y')` of the
  sites of `Δ̃(y)`. With `hsq_divKind` this is term (a). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal Transports SmallFieldBlocks SFBounds

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The initial segments of a shortest path in `Δ̃(y)`** move no matrix by more than the factor `2⁸`. -/
lemma prefix_transport (hLT : 10 < S.L ^ S.mT) {U : Config N (SequenceAverages.N0 S)} (y : Bp S)
    (hV : VectorBlockTransports S U y 2) {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hγ : IsShortest x x' γ) (π : List (Bond (SequenceAverages.N0 S))) (hπ : π <+: γ) (Z : Mat) :
    ‖Ad (U.hol π) Z‖ ≤ 2 ^ 8 * ‖Z‖ := by
  have hb := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hγ hx hx'
  have hpos : 0 < S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
  have hlen : γ.length ≤ 8 * S.L ^ S.toDomSeq.sc y.1 := by
    rw [hγ.2.2]
    have h1 := d1_le_four_dinf' x x'
    have h2 := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm y.1 x'] at h2
    omega
  obtain ⟨t, rfl⟩ := hπ
  have hpπ := (isPath_append.1 hγ.1).1
  refine WalkLocal.hol_chunks (fun z => Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1)
    (fun z γ' hz hp hl Z' => hV z γ' (Or.inl hz) hp hl Z') 8 x π hpπ hx
    (fun b hbπ => by have := (hb b (List.mem_append_left t hbπ)).2; omega) ?_ Z
  simp only [List.length_append] at hlen
  omega

/-- **The Hölder modulus from the bond differences**: `[g]_{β;y} ≤ 2¹¹a₀a_yM`. -/
theorem holder_of_bonds (hLT : 10 < S.L ^ S.mT) {U : Config N (SequenceAverages.N0 S)} (y : Bp S)
    (hV : VectorBlockTransports S U y 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (g : Fine → Mat) {M : ℝ}
    (hM : 0 ≤ M)
    (hb : ∀ b : Bond (SequenceAverages.N0 S), Blocks.dinf b.site y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf b.plus y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖bondDiff U g b‖ ≤ SequenceAverages.a0 S * M) :
    localHolder U β (fun _ : Unit => g) y ≤ 2 ^ 11 * (SequenceAverages.a0 S * aB S y) * M := by
  have ha0 := SequenceAverages.a0_pos S
  have haB := aB_pos S y
  refine Real.sSup_le ?_ (by positivity)
  rintro t ⟨-, x, x', γ, hx, hx', hne, hγ, rfl⟩
  change Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 at hx
  change Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 at hx'
  have hd1 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
  set r := (Blocks.d1 x x' : ℝ) / aB S y with hr
  have hr0 : 0 < r := div_pos hd1 haB
  have hr8 : r ≤ 8 := by
    rw [hr, div_le_iff₀ haB]
    have h4 := d1_le_four_dinf' x x'
    have ht := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm y.1 x'] at ht
    have : Blocks.d1 x x' ≤ 8 * S.L ^ S.toDomSeq.sc y.1 := by omega
    have : (Blocks.d1 x x' : ℝ) ≤ 8 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast this
    exact this
  have hpath := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hγ hx hx'
  have htel := telescope_le U g γ x 1 hγ.1 (fun π hπ Z => by
    rw [Ad_one]
    exact prefix_transport hLT y hV hx hx' hγ π hπ Z)
  rw [Ad_one, hγ.2.1] at htel
  have hsum : (γ.map fun b => ‖bondDiff U g b‖).sum ≤ γ.length * (SequenceAverages.a0 S * M) := by
    have := List.sum_le_card_nsmul (γ.map fun b => ‖bondDiff U g b‖) (SequenceAverages.a0 S * M) (by
      intro z hz
      obtain ⟨b, hbγ, rfl⟩ := List.mem_map.1 hz
      have hbb := hpath b hbγ
      have hpos : 0 < S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
      exact hb b (by omega) (by omega))
    rwa [List.length_map, nsmul_eq_mul] at this
  rw [hγ.2.2] at hsum
  have hdiff : ‖Ad (U.hol γ) (g x') - g x‖ ≤ 2 ^ 8 * (Blocks.d1 x x' * (SequenceAverages.a0 S * M)) :=
    htel.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have hw : 0 ≤ r ^ (-β) := Real.rpow_nonneg hr0.le _
  have hr8' := rpow_ratio_le hr0 hr8 hβ0 hβ1
  have hd1r : (Blocks.d1 x x' : ℝ) = r * aB S y := by rw [hr, div_mul_cancel₀ _ haB.ne']
  calc r ^ (-β) * ‖Ad (U.hol γ) ((fun _ : Unit => g) () x') - (fun _ : Unit => g) () x‖
      ≤ r ^ (-β) * (2 ^ 8 * (Blocks.d1 x x' * (SequenceAverages.a0 S * M))) :=
        mul_le_mul_of_nonneg_left hdiff hw
    _ = 2 ^ 8 * (r ^ (-β) * r) * (SequenceAverages.a0 S * aB S y) * M := by rw [hd1r]; ring
    _ ≤ 2 ^ 8 * 8 * (SequenceAverages.a0 S * aB S y) * M := by gcongr
    _ = 2 ^ 11 * (SequenceAverages.a0 S * aB S y) * M := by ring

/-- **The difference of a field along a bond** with both ends in `Δ̃(y)`: at most `2a₀` times the field norm of the block
of one of its ends. -/
lemma bond_field_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fine → Mat) (y : Bp S)
    (hV : VectorBlockTransports S U y 2) (b : Bond (SequenceAverages.N0 S))
    (hbs : Blocks.dinf b.site y.1 < S.L ^ S.toDomSeq.sc y.1) {M : ℝ}
    (hM : ∀ z, z = b.site ∨ z = b.plus → retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) ≤ M) :
    ‖bondDiff U u b‖ ≤ SequenceAverages.a0 S * (2 * M) := by
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨s, μ, pos⟩ := b
  cases pos with
  | true =>
    have e : bondDiff U u ⟨s, μ, true⟩ = Dfw 1 U μ u s := by
      simp [bondDiff, Config.val, Bond.plus, Dfw]
    rw [e]
    have h1 := Dfw_pt_le_field U β u (bcB S s) μ (mem_blockOf_bcB s)
    have h2 := hM s (Or.inl rfl)
    have hN0 : 0 ≤ retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S s) := field_nonneg U β _ _
    calc ‖Dfw 1 U μ u s‖ ≤ SequenceAverages.a0 S * retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S s) := h1
      _ ≤ SequenceAverages.a0 S * (2 * M) := by
          gcongr
          linarith
  | false =>
    set w := s - unit _ μ with hw
    have hws : w + unit _ μ = s := by rw [hw]; abel
    have e : bondDiff U u ⟨s, μ, false⟩ = -Ad (U.val ⟨s, μ, false⟩) (Dfw 1 U μ u w) := by
      have hv : U.val ⟨s, μ, false⟩ = (U μ w)⁻¹ := by simp [Config.val, hw]
      simp only [bondDiff, Bond.plus, Bool.false_eq_true, if_false, Dfw, inv_one, one_smul]
      rw [hv, hws, Ad_sub, ← Ad_mul, inv_mul_cancel, Ad_one]
      abel
    rw [e, norm_neg]
    have hpath : IsPath s [⟨s, μ, false⟩] := ⟨rfl, trivial⟩
    have hlen : [(⟨s, μ, false⟩ : Bond (SequenceAverages.N0 S))].length ≤ S.L ^ S.toDomSeq.sc y.1 := by
      simp only [List.length_singleton]
      exact pow_pos S.Lpos _
    have hT := hV s [⟨s, μ, false⟩] (Or.inl hbs) hpath hlen (Dfw 1 U μ u w)
    have hhol : U.hol [⟨s, μ, false⟩] = U.val ⟨s, μ, false⟩ := by simp [Config.hol]
    rw [hhol] at hT
    have h1 := Dfw_pt_le_field U β u (bcB S w) μ (mem_blockOf_bcB w)
    have h2 := hM w (Or.inr (by simp [Bond.plus, hw]))
    have hN0 : 0 ≤ retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S w) := field_nonneg U β _ _
    calc ‖Ad (U.val ⟨s, μ, false⟩) (Dfw 1 U μ u w)‖ ≤ 2 * ‖Dfw 1 U μ u w‖ := hT
      _ ≤ 2 * (SequenceAverages.a0 S * retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S w)) := by gcongr
      _ ≤ SequenceAverages.a0 S * (2 * M) := by nlinarith

/-- **The block norm of `(0, u, 0)` for a field `u`**: `[(0, u, 0)]_y ≤ (L² + 2¹²)M` when the field norms of the blocks of
the sites of `Δ̃(y)` are at most `M` and their spacings at most `L²a_y`. -/
theorem divKind_field_le (hLT : 10 < S.L ^ S.mT) (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (u : Fine → Mat) (y : Bp S) (hV : VectorBlockTransports S U y 2) {M : ℝ} (hM0 : 0 ≤ M)
    (hreg : ∀ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 →
      retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), u,
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤ ((S.L : ℝ) ^ 2 + 2 ^ 12) * M := by
  have ha0 := SequenceAverages.a0_pos S
  have haB := aB_pos S y
  have hsp : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 haB
  have hL : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 := by positivity
  -- the supremum
  have hS : supSet (fun _ : Unit => u) (blockTilde y) ≤ (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by
    refine supSet_le _ _ (by positivity) fun x hx => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => ?_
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
    calc ‖u x‖ ≤ SequenceAverages.a0 S * aB S (bcB S x) * retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S x) :=
          h4.trans h2
      _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * aB S y) * M := by gcongr
      _ = (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by ring
  -- the Hölder modulus
  have hH : localHolder U β (fun _ : Unit => u) y ≤ 2 ^ 11 * (SequenceAverages.a0 S * aB S y) * (2 * M) :=
    holder_of_bonds hLT y hV hβ0 hβ1 u (by positivity) fun b hbs hbp =>
      bond_field_le U β u y hV b hbs fun z hz => by
        rcases hz with rfl | rfl
        · exact (hreg _ hbs).1
        · exact (hreg _ hbp).1
  rw [divKind_psi_eq]
  calc (SequenceAverages.a0 S * aB S y)⁻¹ *
        (supSet (fun _ : Unit => u) (blockTilde y) + localHolder U β (fun _ : Unit => u) y)
      ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M +
          2 ^ 11 * (SequenceAverages.a0 S * aB S y) * (2 * M)) :=
        mul_le_mul_of_nonneg_left (add_le_add hS hH) (inv_nonneg.2 hsp.le)
    _ = ((S.L : ℝ) ^ 2 + 2 ^ 12) * M := by field_simp

end WalkFamilies
end CoreLean

end
