module

public import CoreLean.PairTerms6
public import CoreLean.LAIII14
public import CoreLean.LAIII16

@[expose] public section

/-! # `prop:localised-action`(iii): the sum over the pairs of the old terms

BALABAN_CORE.tex, proof of `prop:localised-action`(iii): "For the constituents of the second kind the same count applies
with `eq:constituent-action`: the cube `X'` has a diameter of at most `3a_j`, so that `X̂'` consists of at most `2⁴`
cubes, `#(Y ∖ X̂') ⩾ #(Y) − 2⁴`, and `e^{−(κ₁−1)#(Y∖X̂')} ⩽ e^{16κ₁}e^{−κd_n(Y)}e^{−#(Y)}`; and
`i_{X'} − 2 ⩽ λ(X_τ) ⩽ j + N_t`, the set being small."

* `card_hat_near`: the cubes of `π_n` containing a point within `s` (the side of `π_n`) of a point are at most `4⁴`.
* `sum_pairs_le`: for the pairs `(j, z)` of a finite set which are not treated by their boxes with `X̂' ⊂ Y`, and numbers
  `f(τ) ⩾ 0` with `f(j, z) ⩽ A'ω^{n−j−N_t−3}e^{−(κ_p−1)#(Y∖X̂')}`,
  `Σ_τ f(τ) ⩽ A'e^{256κ_p}·16M⁴(N_t + 5)L^{4(N_t+3)}e^{−κd_n(Y)}`: the pairs grouped by their scale, the base points
  `z` counted by `card_points_union_le` (`ef z ∈ X̂' ⊂ Y`), `#(X̂') ⩽ 4⁴`, `d_n(Y) ⩽ #(Y)` (`linearSize_le_card`),
  `κ_p − 1 ⩾ κ + 1`, and `scale_sum_le` with `r = N_t + 3`. (The core counts `2⁴` cubes in `X̂'`; `4⁴` is the count of
  `card_hat_near`.)
* `IsPairIn`, `card_hat_near`, `sum_pairs_le`. -/

open Set Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices DomainGrid SeqDom SequenceAverages WalkFamilies

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- A pair not treated by its box whose union `X̂'` lies in `Y`. -/
def IsPairIn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (OD : RetainedSmallField.OldTermData S n)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) : RetainedSmallField.OldTerm S → Prop
  | .triple _ _ _ => False
  | .pair j z => ¬ RetainedSmallField.TreatedByBox S OD (.pair j z) ∧
      hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y

/-- **The cubes of `π_n` near a point** (see the module documentation). -/
theorem card_hat_near (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k) {A : Set (Tor (ellT S.L S.mT))}
    {p : Tor (ellT S.L S.mT)} (hA : ∀ y ∈ A, dist y p ≤ RetainedSmallField.gridSide S (S.L ^ S.mM) n) :
    (hatCells S n mw hmw' hC hmn A).card ≤ 4 ^ 4 := by
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) n := RetainedSmallField.gridSide_pos S S.mM n
  have : NeZero (RetainedSmallField.scaleCells S n) :=
    ⟨by unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity⟩
  have h := card_lat_points_le hs (RetainedSmallField.scale_period S hnk) (hatCells S n mw hmw' hC hmn A) {p} 3
    fun c hc => by
      obtain ⟨hcL, x, hxA, hxc⟩ := Finset.mem_filter.1 hc
      refine ⟨(lat_piSide_finite (S := TT) hmn).mem_toFinset.1 hcL, p, Finset.mem_singleton_self _, mem_cell.2 ?_⟩
      have h1 : ‖S.ef x - c‖ ≤ RetainedSmallField.gridSide S (S.L ^ S.mM) n / 2 := mem_cell.1 hxc
      have h2 : ‖S.ef x - p‖ ≤ RetainedSmallField.gridSide S (S.L ^ S.mM) n := by
        rw [← dist_eq_norm]; exact hA _ hxA
      calc ‖c - p‖ = ‖(S.ef x - p) - (S.ef x - c)‖ := by congr 1; abel
        _ ≤ ‖S.ef x - p‖ + ‖S.ef x - c‖ := norm_sub_le _ _
        _ ≤ 3 * RetainedSmallField.gridSide S (S.L ^ S.mM) n / 2 := by linarith
        _ = ((3 : ℕ) : ℝ) * RetainedSmallField.gridSide S (S.L ^ S.mM) n / 2 := by norm_num
  calc (hatCells S n mw hmw' hC hmn A).card ≤ ({p} : Finset (Tor (ellT S.L S.mT))).card * (3 + 1) ^ 4 := h
    _ = 4 ^ 4 := by rw [Finset.card_singleton]; norm_num

/-- The site of a pair. -/
def OldTerm.pairPt : RetainedSmallField.OldTerm S → Site (SequenceAverages.N0 S)
  | .triple _ _ _ => 0
  | .pair _ z => z

/-- **The sum over the pairs** (see the module documentation). -/
theorem sum_pairs_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hn : n + 1 ≤ S.k) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    (OD : RetainedSmallField.OldTermData S n) (T₀ : Finset (RetainedSmallField.OldTerm S))
    (hT₀ : ∀ τ ∈ T₀, τ.Mem OD)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    {κ κp ω A : ℝ} (hκ : 0 ≤ κ) (hκp : κ + 1 ≤ κp - 1) (hω : 0 ≤ ω) (hLω : (S.L : ℝ) ^ 4 * ω ≤ 1 / 2) (hA : 0 ≤ A)
    (f : RetainedSmallField.OldTerm S → ℝ) (hf0 : ∀ τ, 0 ≤ f τ)
    (hf : ∀ j z, RetainedSmallField.OldTerm.pair j z ∈ T₀ →
      ¬ RetainedSmallField.TreatedByBox S OD (.pair j z) →
      hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y →
      f (.pair j z) ≤ A * ω ^ (n - j - (OD.Nt + 3)) *
        Real.exp (-((κp - 1) * ((Y \ hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)).card : ℝ)))) :
    ∑ τ ∈ T₀.filter (IsPairIn S n mw hmw' hC hmn OD Y), f τ ≤
      A * Real.exp (256 * κp) * (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) *
        Real.exp (-(κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) := by
  have hnk : n ≤ S.k := by omega
  set T' := T₀.filter (IsPairIn S n mw hmw' hC hmn OD Y) with hT'
  set D := RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) with hD
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) ≤ S.L := by linarith
  have hM2 : 2 ≤ S.L ^ S.mM := by
    have h3 := S.three_le_L
    exact (le_trans (by omega) (Nat.le_self_pow (by norm_num) S.L)).trans hML
  have hRHS0 : 0 ≤ A * Real.exp (256 * κp) * (16 * (S.L : ℝ) ^ (4 * S.mM) *
      ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) * Real.exp (-(κ * D)) := by positivity
  -- the elements of `T'`
  have hmemT' : ∀ τ ∈ T', ∃ j z, τ = .pair j z ∧ .pair j z ∈ T₀ ∧
      ¬ RetainedSmallField.TreatedByBox S OD (.pair j z) ∧
      hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y := by
    intro τ hτ
    obtain ⟨hτ0, hτd⟩ := Finset.mem_filter.1 hτ
    rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
    · exact absurd hτd (by simp [IsPairIn])
    · exact ⟨j, z, rfl, hτ0, hτd.1, hτd.2⟩
  -- the base point of a pair lies in a cube of its union
  have hzY : ∀ j z, j ≤ n → hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y →
      S.ef z ∈ centreYc S n mw hmw' hC Y := fun j z hj hsub => by
    obtain ⟨c, hcL, hzc⟩ := cells_cover (piSide_pos (S := TT) S.mM n) (S.ef z)
    have hzX : S.ef z ∈ RetainedSmallField.actCube S j z :=
      ⟨z, fun μ => by simp [Blocks.cd], rfl⟩
    exact mem_iUnion₂.2 ⟨c, hsub (Finset.mem_filter.2 ⟨(lat_piSide_finite (S := TT) hmn).mem_toFinset.2 hcL,
      z, hzX, hzc⟩), hzc⟩
  by_cases hYne : Y.Nonempty
  swap
  · -- no union of cubes of `Y`: no pairs
    have hempty : T' = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun τ hτ => hYne ?_
      obtain ⟨j, z, rfl, hmem, -, hsub⟩ := hmemT' τ hτ
      obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 (hzY j z (RetainedSmallField.OldTerm.scale_mem (hT₀ _ hmem)).2 hsub)
      exact ⟨c, hc⟩
    rw [hempty, Finset.sum_empty]
    exact hRHS0
  -- `d_n(Y) ⩽ #(Y)`
  have hDY : D ≤ (Y.card : ℝ) := by
    have hne : (centreYc S n mw hmw' hC Y).Nonempty := by
      obtain ⟨c, hc⟩ := hYne
      have hcc : c ∈ cell (piSide (S := TT) S.mM n) c := by
        rw [mem_cell, sub_self, norm_zero]; exact div_nonneg (piSide_pos (S := TT) S.mM n).le (by norm_num)
      exact ⟨c, mem_iUnion₂.2 ⟨c, hc, hcc⟩⟩
    have h := PairTerms.linearSize_le_card (S := S) hnk hYd hne (C := Y)
      (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hYL hc)) rfl
    exact le_trans h ((sub_le_self _ zero_le_one).trans_eq rfl)
  -- the bound of one pair
  set E := Real.exp (256 * (κp - 1)) * Real.exp (-(κ * D)) * Real.exp (-(Y.card : ℝ)) with hE
  have hone : ∀ j z, RetainedSmallField.OldTerm.pair j z ∈ T' →
      f (.pair j z) ≤ A * ω ^ (n - j - (OD.Nt + 3)) * E := by
    intro j z hτ
    obtain ⟨j', z', he, hmem, hnot, hsub⟩ := hmemT' _ hτ
    simp only [RetainedSmallField.OldTerm.pair.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hj1, hjn, -, -⟩ := hT₀ _ hmem
    refine (hf j z hmem hnot hsub).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- `#(X̂') ⩽ 4⁴`
    have hhat : (hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)).card ≤ 4 ^ 4 :=
      card_hat_near S n mw hmw' hC hmn hnk (p := S.ef z) fun y hy => by
        obtain ⟨y', hy', rfl⟩ := hy
        refine (RetainedSmallField.dist_cubeX S hy').trans ?_
        have h1 : sp S.L S.k j ≤ sp S.L S.k n := by
          unfold sp
          have heta : 0 < eta S.L S.k := by have := Lattices.sp_pos (k := S.k) S.Lpos 0; simpa [sp] using this
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hjn) heta.le
        have e : RetainedSmallField.gridSide S (S.L ^ S.mM) n = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := rfl
        rw [e]
        have hM2' : (2 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM2
        calc 2 * sp S.L S.k j ≤ 2 * sp S.L S.k n := by linarith
          _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n :=
            mul_le_mul_of_nonneg_right hM2' (Lattices.sp_pos (k := S.k) S.Lpos n).le
    have hcard : (Y.card : ℝ) - 4 ^ 4 ≤
        ((Y \ hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)).card : ℝ) := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 : ((hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)).card : ℝ) ≤ 4 ^ 4 := by
        exact_mod_cast hhat
      have h3 : ((Y \ hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)).card : ℝ) +
          ((hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)).card : ℝ) = (Y.card : ℝ) := by
        exact_mod_cast h1
      linarith
    rw [hE, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hκp1 : 0 ≤ κp - 1 := by linarith
    have h1 : (κp - 1) * ((Y.card : ℝ) - 4 ^ 4) ≤ (κp - 1) *
        ((Y \ hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard hκp1
    have h2 : (κ + 1) * (Y.card : ℝ) ≤ (κp - 1) * (Y.card : ℝ) := mul_le_mul_of_nonneg_right hκp (Nat.cast_nonneg _)
    have h3 : κ * D ≤ κ * (Y.card : ℝ) := mul_le_mul_of_nonneg_left hDY hκ
    linarith
  -- the pairs grouped by their scales
  have hscale : ∀ τ ∈ T', τ.scale ∈ range (n + 1) := fun τ hτ => by
    obtain ⟨j, z, rfl, hmem, -, -⟩ := hmemT' τ hτ
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (RetainedSmallField.OldTerm.scale_mem (hT₀ _ hmem)).2)
  rw [← Finset.sum_fiberwise_of_maps_to hscale]
  have hstep : ∀ j ∈ range (n + 1), ∑ τ ∈ T'.filter (fun τ => τ.scale = j), f τ ≤
      ((Y.card * (S.L ^ S.mM * S.L ^ (n - j) + 1) ^ 4 : ℕ) : ℝ) * (A * ω ^ (n - j - (OD.Nt + 3)) * E) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    set Tj := T'.filter (fun τ => τ.scale = j) with hTj
    have hTjm : ∀ τ ∈ Tj, ∃ z, τ = .pair j z ∧ .pair j z ∈ T' := fun τ hτ => by
      obtain ⟨hτT', hτj⟩ := Finset.mem_filter.1 hτ
      obtain ⟨j', z, rfl, -, -, -⟩ := hmemT' τ hτT'
      simp only [RetainedSmallField.OldTerm.scale] at hτj
      subst hτj
      exact ⟨z, rfl, hτT'⟩
    have hb : ∀ τ ∈ Tj, f τ ≤ A * ω ^ (n - j - (OD.Nt + 3)) * E := fun τ hτ => by
      obtain ⟨z, rfl, hz⟩ := hTjm τ hτ
      exact hone j z hz
    have hcount : (Tj.card : ℝ) ≤ ((Y.card * (S.L ^ S.mM * S.L ^ (n - j) + 1) ^ 4 : ℕ) : ℝ) := by
      have hinj : Set.InjOn (fun τ => S.ef (OldTerm.pairPt S τ)) Tj := fun τ hτ τ' hτ' e => by
        obtain ⟨z, rfl, -⟩ := hTjm τ hτ
        obtain ⟨z', rfl, -⟩ := hTjm τ' hτ'
        simp only [OldTerm.pairPt] at e
        rw [GridMaps.ef_inj e]
      have h1 := card_points_union_le S n mw hmw' hC hjn hnk Y (Tj.image fun τ => S.ef (OldTerm.pairPt S τ))
        fun w hw => by
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hw
          obtain ⟨z, rfl, hz⟩ := hTjm τ hτ
          obtain ⟨hmem, -, hsub⟩ := Finset.mem_filter.1 hz
          obtain ⟨-, -, hzL, -⟩ := hT₀ _ hmem
          exact ⟨Lattices.SeqDom.ef_mem_TL_of S hzL, hzY j z hjn hsub⟩
      rw [Finset.card_image_of_injOn hinj] at h1
      exact_mod_cast h1
    have hb0 : 0 ≤ A * ω ^ (n - j - (OD.Nt + 3)) * E := by positivity
    calc ∑ τ ∈ Tj, f τ ≤ ∑ _τ ∈ Tj, A * ω ^ (n - j - (OD.Nt + 3)) * E := Finset.sum_le_sum hb
      _ = (Tj.card : ℝ) * (A * ω ^ (n - j - (OD.Nt + 3)) * E) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hb0
  -- the sum over the scales
  have hpow : ∀ j ∈ range (n + 1), ((S.L ^ S.mM * S.L ^ (n - j) + 1 : ℕ) : ℝ) ^ 4 ≤
      16 * (S.L : ℝ) ^ (4 * S.mM) * (S.L : ℝ) ^ (4 * (n - j)) := fun j _ => by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (n - j) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hL1) (one_le_pow₀ hL1)
    have h2 : ((S.L ^ S.mM * S.L ^ (n - j) + 1 : ℕ) : ℝ) ≤ 2 * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (n - j)) := by
      push_cast; linarith
    calc ((S.L ^ S.mM * S.L ^ (n - j) + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (n - j))) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h2 4
      _ = 16 * (S.L : ℝ) ^ (4 * S.mM) * (S.L : ℝ) ^ (4 * (n - j)) := by
          ring
  have hsc := scale_sum_le hL1 hω hLω (OD.Nt + 3) (n + 1)
  have hrefl : ∑ j ∈ range (n + 1), (S.L : ℝ) ^ (4 * (n - j)) * ω ^ (n - j - (OD.Nt + 3)) =
      ∑ m ∈ range (n + 1), (S.L : ℝ) ^ (4 * m) * ω ^ (m - (OD.Nt + 3)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    rw [show n - (n + 1 - 1 - m) = m by omega]
  have hE0 : 0 ≤ E := by positivity
  have hYe : (Y.card : ℝ) * Real.exp (-(Y.card : ℝ)) ≤ 1 := mul_exp_neg_le_one _
  calc ∑ j ∈ range (n + 1), ∑ τ ∈ T'.filter (fun τ => τ.scale = j), f τ
      ≤ ∑ j ∈ range (n + 1), ((Y.card * (S.L ^ S.mM * S.L ^ (n - j) + 1) ^ 4 : ℕ) : ℝ) *
          (A * ω ^ (n - j - (OD.Nt + 3)) * E) := Finset.sum_le_sum hstep
    _ ≤ ∑ j ∈ range (n + 1), (Y.card : ℝ) * (16 * (S.L : ℝ) ^ (4 * S.mM) * (S.L : ℝ) ^ (4 * (n - j))) *
          (A * ω ^ (n - j - (OD.Nt + 3)) * E) := Finset.sum_le_sum fun j hj => by
        push_cast
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := hpow j hj
        push_cast at this
        exact this
    _ = (Y.card : ℝ) * 16 * (S.L : ℝ) ^ (4 * S.mM) * A * E *
          ∑ j ∈ range (n + 1), (S.L : ℝ) ^ (4 * (n - j)) * ω ^ (n - j - (OD.Nt + 3)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (Y.card : ℝ) * 16 * (S.L : ℝ) ^ (4 * S.mM) * A * E *
          (((OD.Nt + 3 : ℕ) : ℝ) + 2) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)) := by
        rw [hrefl, mul_assoc _ (((OD.Nt + 3 : ℕ) : ℝ) + 2)]
        exact mul_le_mul_of_nonneg_left hsc (by positivity)
    _ = A * Real.exp (256 * (κp - 1)) * (16 * (S.L : ℝ) ^ (4 * S.mM) *
          ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) * Real.exp (-(κ * D)) *
          ((Y.card : ℝ) * Real.exp (-(Y.card : ℝ))) := by rw [hE]; push_cast; ring
    _ ≤ A * Real.exp (256 * κp) * (16 * (S.L : ℝ) ^ (4 * S.mM) *
          ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) * Real.exp (-(κ * D)) * 1 := by
        gcongr
        · linarith
    _ = _ := by rw [mul_one]

end RetainedUnit
end CoreLean
