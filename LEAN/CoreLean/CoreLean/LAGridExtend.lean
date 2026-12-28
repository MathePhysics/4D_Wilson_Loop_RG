module

public import CoreLean.GridDG3
public import CoreLean.PairTerms10
public import CoreLean.LocalisedActionStatement

@[expose] public section

/-! # The extension of a grid map of the step to a neighbourhood

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps (l. 11620). The grid map of the statement is a map of `Z`,
and the comparison of the two settings uses it on the sites within `12Ma_n` of `Z`, which lie in `𝒪` by the condition on
`Z`. The extension exists: `Z` is a union of cubes of `π_{n+1}` of the side `W = L^{m_M+n+1}` in the unit `a₀`, so the
lifts of its sites fill an interval of the length `eW` in every coordinate, and `2eW < N₀ = 2qW` gives `e ⩽ q − 1`; the
neighbourhood has lifts in a box of the side `(q − 1)W + 24L^{m_M+n} < qW = N₀/2`, as `24 < L`.
* `nearZ` : the sites within `12L^{m_M+n} − 1` of `Ẑ`; `boxes_of_cubeUnion` : `Ẑ` as a union of boxes.
* `exists_extend` : the extension of the grid map.
* `nearZ_sub_stepO`, `nearZ_centre`, `nearZ_deep` : the neighbourhood lies in `𝒪`, contains the centres of its cells,
  and the boxes of the radius `13L^{m_M+n}` about the centres of the cells of `Y`, `Ỹ ⊂ Z`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices SeqDom SequenceAverages LatticePaths WalkFamilies RetainedSmallField RetainedUnit

/-- **The sites within `12L^{m_M+n} − 1` of `Ẑ`.** -/
def nearZ (S : SeqDom) (n : ℕ) (Z : Set (Tor (ellT S.L S.mT))) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ z ∈ fineSet S Z, Blocks.dinf x z ≤ 12 * S.L ^ (S.mM + n) - 1}

lemma sub_nearZ (S : SeqDom) (n : ℕ) (Z : Set (Tor (ellT S.L S.mT))) : fineSet S Z ⊆ nearZ S n Z :=
  fun x hx => ⟨x, hx, by rw [CoreLean.RetainedUnit.dinf_self_zero]; exact Nat.zero_le _⟩

lemma dinf_le_iff_vma {N₀ : ℕ} [NeZero N₀] {x y : Site N₀} {r : ℕ} :
    Blocks.dinf x y ≤ r ↔ ∀ μ, |(x μ - y μ).valMinAbs| ≤ (r : ℤ) := by
  unfold Blocks.dinf
  rw [Finset.sup_le_iff]
  refine ⟨fun h μ => ?_, fun h μ _ => ?_⟩
  · have := h μ (Finset.mem_univ _)
    unfold Blocks.cd at this
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · have := h μ
    rw [Int.abs_eq_natAbs] at this
    unfold Blocks.cd
    exact_mod_cast this

/-- The half side of the cells and `N₀` in the unit of the cells. -/
lemma half_add (S : SeqDom) (j : ℕ) : 2 * Blocks.half S.L j + 1 = S.L ^ j := Blocks.two_half_add_one S.L_odd _

/-- **`Ẑ` is a union of boxes** of the half side `h`, `2h + 1 = L^{m+n}`, about sites with coordinates in `L^{m+n}ℤ`. -/
lemma boxes_of_cubeUnion {S : SeqDom} {m n : ℕ} {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (piSide (S := S) m n) Z) (hmn : m + n ≤ S.mT + S.k) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ fineSet S Z) :
    ∃ c : Site (SequenceAverages.N0 S), (∀ μ, ((S.L ^ (m + n) : ℕ) : ℤ) ∣ ((c μ).val : ℤ)) ∧
      Blocks.dinf x c ≤ Blocks.half S.L (m + n) ∧
      ∀ y, Blocks.dinf y c ≤ Blocks.half S.L (m + n) → y ∈ fineSet S Z := by
  obtain ⟨C, hC, rfl⟩ := hZ
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (show S.ef x ∈ cubesOf S _ C from hx)
  refine ⟨crd S 0 c, fun μ => ?_, (PairTerms.mem_cell_iff_dinf (hC hc) x).1 hxc, fun y hy =>
    mem_iUnion₂.2 ⟨c, hc, (PairTerms.mem_cell_iff_dinf (hC hc) y).2 hy⟩⟩
  have hin : Blocks.InLat S.L (m + n) (crd S 0 c) := inLat_of_mem_lat S (by rw [latPt_spec S (hC hc)]; exact hC hc)
  obtain ⟨r, hr⟩ := hin μ
  have hdN : S.L ^ (m + n) ∣ SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hmn) _
  rw [hr, ZMod.val_intCast, Int.emod_def]
  exact dvd_sub (Dvd.intro _ rfl) ((Int.natCast_dvd_natCast.2 hdN).mul_right _)

/-- The difference of the lifts of two sites of `X` in the translation case. -/
lemma GridMap.lift_sub {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    (h : τ.isId = false) {x y : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (hy : y ∈ X) (μ : Fin 4) :
    τ.lift x μ = τ.lift y μ + (x μ - y μ).valMinAbs := by
  have hbx := τ.lift_box h x hx μ
  have hby := τ.lift_box h y hy μ
  obtain ⟨hs, -⟩ := τ.side_lt h
  have e2 : x μ - y μ = ((τ.lift x μ - τ.lift y μ : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    rw [← τ.lift_spec h x hx μ, ← τ.lift_spec h y hy μ]; push_cast; ring
  rw [e2, Blocks.valMinAbs_intCast (by omega) (by omega)]
  ring

/-- **The extension of a grid map of a union of boxes to a neighbourhood** (see the module documentation). -/
theorem GridMap.exists_extend {S S' : SeqDom} {n h r q q' : ℕ} {X : Set (Site (SequenceAverages.N0 S))}
    (τ : GridMap S S' n X) (hN : SequenceAverages.N0 S = 2 * q * (2 * h + 1))
    (hN' : SequenceAverages.N0 S' = 2 * q' * (2 * h + 1)) (hr : 2 * r < 2 * h + 1)
    (hX : ∀ x ∈ X, ∃ c : Site (SequenceAverages.N0 S), (∀ μ, ((2 * h + 1 : ℕ) : ℤ) ∣ ((c μ).val : ℤ)) ∧
      Blocks.dinf x c ≤ h ∧ ∀ y, Blocks.dinf y c ≤ h → y ∈ X) :
    ∃ τ' : GridMap S S' n {x | ∃ z ∈ X, Blocks.dinf x z ≤ r}, τ'.σ = τ.σ ∧ ∀ x ∈ X, τ'.map x = τ.map x := by
  -- a site of `X` within `r` of every site of the neighbourhood, the site itself on `X`
  have hp : ∀ x : Site (SequenceAverages.N0 S), ∃ p : Site (SequenceAverages.N0 S),
      ((∃ z ∈ X, Blocks.dinf x z ≤ r) → p ∈ X ∧ Blocks.dinf x p ≤ r) ∧ (x ∈ X → p = x) := fun x => by
    by_cases hx : x ∈ X
    · exact ⟨x, fun _ => ⟨hx, by rw [CoreLean.RetainedUnit.dinf_self_zero]; exact Nat.zero_le _⟩, fun _ => rfl⟩
    · by_cases hz : ∃ z ∈ X, Blocks.dinf x z ≤ r
      · obtain ⟨z, hz, hzr⟩ := hz
        exact ⟨z, fun _ => ⟨hz, hzr⟩, fun h => absurd h hx⟩
      · exact ⟨x, fun h => absurd h hz, fun _ => rfl⟩
  choose p hp1 hp2 using hp
  cases hτ : τ.isId
  · rcases X.eq_empty_or_nonempty with hX0 | hXne
    · have h0 : ∀ x ∈ {x | ∃ z ∈ X, Blocks.dinf x z ≤ r}, False := fun x ⟨z, hz, _⟩ => by rw [hX0] at hz; exact hz
      exact ⟨{ map := τ.map
               σ := τ.σ
               isId := false
               id_spec := fun h => absurd h (by decide)
               lift := τ.lift
               v := τ.v
               corner := τ.corner
               side := τ.side
               lift_spec := fun _ x hx => (h0 x hx).elim
               lift_box := fun _ x hx => (h0 x hx).elim
               side_lt := fun _ => τ.side_lt hτ
               v_dvd := fun _ => τ.v_dvd hτ
               map_spec := fun _ x hx => (h0 x hx).elim }, rfl, fun x _ => rfl⟩
    -- the extreme lifts of `X`
    have hlo : ∀ μ, ∃ x ∈ X, ∀ y ∈ X, τ.lift x μ ≤ τ.lift y μ := fun μ =>
      Set.exists_min_image X (fun x => τ.lift x μ) (Set.toFinite X) hXne
    have hhi : ∀ μ, ∃ x ∈ X, ∀ y ∈ X, τ.lift y μ ≤ τ.lift x μ := fun μ =>
      Set.exists_max_image X (fun x => τ.lift x μ) (Set.toFinite X) hXne
    have hWN : 2 * h + 1 ≤ SequenceAverages.N0 S := by
      have h0 : SequenceAverages.N0 S ≠ 0 := NeZero.ne _
      have hq : q ≠ 0 := fun e => h0 (by rw [hN, e]; ring)
      rw [hN]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hdW : ((2 * h + 1 : ℕ) : ℤ) ∣ (SequenceAverages.N0 S : ℤ) := by
      rw [hN]; exact Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)
    -- the lift of a centre is a multiple of the side
    have hcen : ∀ c ∈ X, (∀ μ, ((2 * h + 1 : ℕ) : ℤ) ∣ ((c μ).val : ℤ)) → ∀ μ, ((2 * h + 1 : ℕ) : ℤ) ∣ τ.lift c μ := by
      intro c hc hd μ
      have h2 : ((c μ).val : ℤ) ≡ τ.lift c μ [ZMOD ((2 * h + 1 : ℕ) : ℤ)] := by
        rw [← τ.lift_spec hτ c hc μ, ZMod.val_intCast]
        exact Int.emod_emod_of_dvd _ hdW
      exact (Int.ModEq.dvd_iff h2).1 (hd μ)
    -- the faces of the box of a centre
    have hface : ∀ x ∈ X, ∀ μ, ∃ a : ℤ, |τ.lift x μ - (2 * h + 1 : ℕ) * a| ≤ h ∧
        (∃ y ∈ X, τ.lift y μ = (2 * h + 1 : ℕ) * a - h) ∧ ∃ y ∈ X, τ.lift y μ = (2 * h + 1 : ℕ) * a + h := by
      intro x hx μ
      obtain ⟨c, hcd, hxc, hbox⟩ := hX x hx
      have hcX : c ∈ X := hbox c (by rw [CoreLean.RetainedUnit.dinf_self_zero]; exact Nat.zero_le _)
      obtain ⟨a, ha⟩ := hcen c hcX hcd μ
      have hoff : ∀ s : ℤ, |s| ≤ h → ∃ y ∈ X, τ.lift y μ = (2 * h + 1 : ℕ) * a + s := by
        intro s hs
        have hsN : 2 * |s| < (SequenceAverages.N0 S : ℤ) := by
          have : ((2 * h + 1 : ℕ) : ℤ) ≤ SequenceAverages.N0 S := by exact_mod_cast hWN
          push_cast at this
          linarith only [this, hs]
        have hv := vma_ofs_sub c (fun _ => s) (fun _ => hsN)
        have hy : ofs c (fun _ => s) ∈ X := hbox _ (dinf_le_iff_vma.2 fun ν => by rw [hv ν]; exact hs)
        exact ⟨_, hy, by rw [τ.lift_sub hτ hy hcX μ, hv μ, ha]⟩
      have h0 : (0 : ℤ) ≤ h := Int.natCast_nonneg _
      refine ⟨a, ?_, ?_, hoff h (by rw [abs_of_nonneg h0])⟩
      · rw [τ.lift_sub hτ hx hcX μ, ha, add_sub_cancel_left]
        exact dinf_le_iff_vma.1 hxc μ
      · obtain ⟨y, hy, hye⟩ := hoff (-h) (by rw [abs_neg, abs_of_nonneg h0])
        exact ⟨y, hy, by rw [hye]; ring⟩
    choose xl hxl hxl' using hlo
    choose xh hxh hxh' using hhi
    obtain ⟨hs, hs'⟩ := τ.side_lt hτ
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = min q q' := ⟨_, rfl⟩
    -- the extent of the lifts
    have hext : ∀ μ, 2 ≤ Q ∧ τ.lift (xh μ) μ + r < τ.lift (xl μ) μ - r + (((Q - 1) * (2 * h + 1) + 2 * r : ℕ) : ℤ) := by
      intro μ
      obtain ⟨a, ha, ⟨y, hy, hye⟩, -⟩ := hface _ (hxl μ) μ
      obtain ⟨b, hb, -, ⟨z, hz, hze⟩⟩ := hface _ (hxh μ) μ
      have e1 : τ.lift (xl μ) μ = (2 * h + 1 : ℕ) * a - h := le_antisymm (hye ▸ hxl' μ y hy) (by
        have := (abs_le.1 ha).1; linarith only [this])
      have e2 : τ.lift (xh μ) μ = (2 * h + 1 : ℕ) * b + h := le_antisymm (by
        have := (abs_le.1 hb).2; linarith only [this]) (hze ▸ hxh' μ z hz)
      have hle := hxl' μ _ (hxh μ)
      have h1 := (τ.lift_box hτ _ (hxl μ) μ).1
      have h2 := (τ.lift_box hτ _ (hxh μ) μ).2
      rw [e1] at h1 hle
      rw [e2] at h2 hle
      have hW : (0 : ℤ) < ((2 * h + 1 : ℕ) : ℤ) := by positivity
      -- `W(b − a + 1) ⩽ side`
      have h3 : ((2 * h + 1 : ℕ) : ℤ) * (b - a + 1) ≤ τ.side := by
        have : ((2 * h + 1 : ℕ) : ℤ) * (b - a + 1) = (2 * h + 1 : ℕ) * b + h - ((2 * h + 1 : ℕ) * a - h) + 1 := by
          push_cast; ring
        rw [this]; linarith only [h1, h2]
      have h4 : ∀ t : ℕ, 2 * τ.side < 2 * t * (2 * h + 1) → b - a + 1 < t := fun t ht => by
        have ht' : 2 * (τ.side : ℤ) < 2 * t * ((2 * h + 1 : ℕ) : ℤ) := by exact_mod_cast ht
        have h5 : ((2 * h + 1 : ℕ) : ℤ) * (b - a + 1) < ((2 * h + 1 : ℕ) : ℤ) * t := by
          linarith only [h3, ht']
        exact lt_of_mul_lt_mul_left h5 hW.le
      have hq := h4 q (hN ▸ hs)
      have hq' := h4 q' (hN' ▸ hs')
      have hbQ : b - a + 1 < (Q : ℤ) := by
        rw [hQ]; push_cast; exact lt_min hq hq'
      -- `a ⩽ b`
      have hab : 0 ≤ b - a := by
        by_contra hcon
        have h6 : b - a + 1 ≤ 0 := by omega
        have h7 : ((2 * h + 1 : ℕ) : ℤ) * (b - a + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hW.le h6
        have h8 : ((2 * h + 1 : ℕ) : ℤ) * (b - a + 1) = (2 * h + 1 : ℕ) * b + h - ((2 * h + 1 : ℕ) * a - h) + 1 := by
          push_cast; ring
        rw [h8] at h7
        linarith only [h7, hle]
      have hQ2 : 2 ≤ Q := by omega
      refine ⟨hQ2, ?_⟩
      have hQc : ((Q - 1 : ℕ) : ℤ) = Q - 1 := by push_cast [show 1 ≤ Q by omega]; ring
      have h9 : ((2 * h + 1 : ℕ) : ℤ) * (b - a + 1) ≤ ((2 * h + 1 : ℕ) : ℤ) * (Q - 1) :=
        mul_le_mul_of_nonneg_left (by omega) hW.le
      have h8 : ((2 * h + 1 : ℕ) : ℤ) * (b - a + 1) = (2 * h + 1 : ℕ) * b + h - ((2 * h + 1 : ℕ) * a - h) + 1 := by
        push_cast; ring
      have h10 : (((Q - 1) * (2 * h + 1) + 2 * r : ℕ) : ℤ) = ((2 * h + 1 : ℕ) : ℤ) * (Q - 1) + 2 * r := by
        rw [← hQc]; push_cast; ring
      rw [e1, e2, h10]
      linarith only [h8, h9]
    have hQ2 : 2 ≤ Q := (hext 0).1
    have hside : ∀ t : ℕ, Q ≤ t → 2 * ((Q - 1) * (2 * h + 1) + 2 * r) < 2 * t * (2 * h + 1) := fun t ht => by
      calc 2 * ((Q - 1) * (2 * h + 1) + 2 * r) < 2 * ((Q - 1) * (2 * h + 1) + (2 * h + 1)) := by omega
        _ = 2 * ((Q - 1 + 1) * (2 * h + 1)) := by ring
        _ = 2 * Q * (2 * h + 1) := by rw [Nat.sub_add_cancel (by omega)]; ring
        _ ≤ 2 * t * (2 * h + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    refine ⟨{ map := fun x ν => ((τ.lift (p x) (τ.σ.symm ν) + (x (τ.σ.symm ν) - p x (τ.σ.symm ν)).valMinAbs + τ.v ν : ℤ) : ZMod (SequenceAverages.N0 S'))
              σ := τ.σ
              isId := false
              id_spec := fun h => absurd h (by decide)
              lift := fun x μ => τ.lift (p x) μ + (x μ - p x μ).valMinAbs
              v := τ.v
              corner := fun μ => τ.lift (xl μ) μ - r
              side := (Q - 1) * (2 * h + 1) + 2 * r
              lift_spec := fun _ x hx μ => ?_
              lift_box := fun _ x hx μ => ?_
              side_lt := fun _ => ⟨hN ▸ hside q (hQ ▸ min_le_left _ _), hN' ▸ hside q' (hQ ▸ min_le_right _ _)⟩
              v_dvd := fun _ => τ.v_dvd hτ
              map_spec := fun _ x _ μ => by beta_reduce; rw [Equiv.symm_apply_apply] }, rfl, fun x hx => ?_⟩
    · rw [Int.cast_add, τ.lift_spec hτ _ (hp1 x hx).1 μ, ZMod.coe_valMinAbs, add_sub_cancel]
    · obtain ⟨hpX, hpr⟩ := hp1 x hx
      have h1 := abs_le.1 (dinf_le_iff_vma.1 hpr μ)
      have h2 := hxl' μ _ hpX
      have h3 := hxh' μ _ hpX
      have h4 := (hext μ).2
      exact ⟨by linarith only [h1.1, h2], by linarith only [h1.2, h3, h4]⟩
    · funext ν
      obtain ⟨μ, rfl⟩ := τ.σ.surjective ν
      show ((τ.lift (p x) (τ.σ.symm (τ.σ μ)) + (x (τ.σ.symm (τ.σ μ)) - p x (τ.σ.symm (τ.σ μ))).valMinAbs + τ.v (τ.σ μ) : ℤ) :
        ZMod (SequenceAverages.N0 S')) = τ.map x (τ.σ μ)
      rw [Equiv.symm_apply_apply]
      rw [hp2 x hx, sub_self, ZMod.valMinAbs_zero, add_zero, τ.map_spec hτ x hx μ]
  · obtain ⟨hNN, hval⟩ := τ.id_spec hτ
    refine ⟨{ map := fun x ν => (((x (τ.σ.symm ν)).val : ℕ) : ZMod (SequenceAverages.N0 S'))
              σ := τ.σ
              isId := true
              id_spec := fun _ => ⟨hNN, fun x _ μ => by
                beta_reduce; rw [Equiv.symm_apply_apply, ZMod.val_natCast, Nat.mod_eq_of_lt]; rw [← hNN]; exact ZMod.val_lt _⟩
              lift := τ.lift
              v := τ.v
              corner := τ.corner
              side := τ.side
              lift_spec := fun h => absurd h (by decide)
              lift_box := fun h => absurd h (by decide)
              side_lt := fun h => absurd h (by decide)
              v_dvd := fun h => absurd h (by decide)
              map_spec := fun h => absurd h (by decide) }, rfl, fun x hx => ?_⟩
    funext ν
    obtain ⟨μ, rfl⟩ := τ.σ.surjective ν
    show (((x (τ.σ.symm (τ.σ μ))).val : ℕ) : ZMod (SequenceAverages.N0 S')) = τ.map x (τ.σ μ)
    rw [Equiv.symm_apply_apply]
    rw [← hval x hx μ, ZMod.natCast_zmod_val]

/-- **A bounded offset is the sum of offsets of two bounds.** -/
lemma exists_clamp {w : Fin 4 → ℤ} {A B : ℕ} (hw : ∀ ν, |w ν| ≤ (A : ℤ) + B) :
    ∃ u : Fin 4 → ℤ, (∀ ν, |u ν| ≤ (A : ℤ)) ∧ ∀ ν, |w ν - u ν| ≤ (B : ℤ) := by
  refine ⟨fun ν => max (-(A : ℤ)) (min A (w ν)), fun ν => ?_, fun ν => ?_⟩
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
  · have h := abs_le.1 (hw ν)
    simp only
    rw [abs_le]
    omega

/-- The distance of two offsets of a site. -/
lemma dinf_ofs_le' {N₀ : ℕ} [NeZero N₀] (x : Site N₀) {w u : Fin 4 → ℤ} {B : ℕ} (h : ∀ ν, |w ν - u ν| ≤ (B : ℤ)) :
    Blocks.dinf (ofs x w) (ofs x u) ≤ B := by
  refine Finset.sup_le fun ν _ => ?_
  have e : ofs x w ν - ofs x u ν = ((w ν - u ν : ℤ) : ZMod N₀) := by unfold ofs; simp
  rw [e]
  refine (Blocks.cd_intCast_le _).trans ?_
  have := h ν
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

lemma dinf_ofs_self_le {N₀ : ℕ} [NeZero N₀] (x : Site N₀) {w : Fin 4 → ℤ} {B : ℕ} (h : ∀ ν, |w ν| ≤ (B : ℤ)) :
    Blocks.dinf (ofs x w) x ≤ B := by
  have := dinf_ofs_le' x (w := w) (u := 0) (B := B) fun ν => by rw [Pi.zero_apply, sub_zero]; exact h ν
  rwa [ofs_zero] at this

section Step

variable {S : SeqDom} {n : ℕ} {Z : Set (Tor (ellT S.L S.mT))}

/-- `2h + 1 = P ⩾ 5` for the cells of `π_n`. -/
lemma cell_nums (hM : 5 ≤ S.L ^ S.mM) : 2 * Blocks.half S.L (S.mM + n) + 1 = S.L ^ (S.mM + n) ∧
    5 ≤ S.L ^ (S.mM + n) :=
  ⟨half_add S _, hM.trans (Nat.pow_le_pow_right S.Lpos (Nat.le_add_right _ _))⟩

/-- **The neighbourhood lies in the region of the step** (`IsInner`). -/
theorem nearZ_sub_stepO (hM : 5 ≤ S.L ^ S.mM) (hZ : IsInner S n Z) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ nearZ S n Z) : S.ef x ∈ stepO S n := by
  obtain ⟨z, hz, hxz⟩ := hx
  obtain ⟨-, hP⟩ := cell_nums (S := S) (n := n) hM
  have ha := CoreLean.SequenceAverages.a0_pos S
  have hside : gridSide S (S.L ^ S.mM) n = ((S.L ^ (S.mM + n) : ℕ) : ℝ) * SequenceAverages.a0 S := by
    rw [GridMaps.gridSide_eq_piSide, piSide_eq_a0]
  obtain ⟨u, hu, hu'⟩ := exists_clamp (w := fun ν => (x ν - z ν).valMinAbs) (A := 2 * S.L ^ (S.mM + n))
    (B := 10 * S.L ^ (S.mM + n) - 1) fun ν => (dinf_le_iff_vma.1 hxz ν).trans (by omega)
  by_contra hcon
  have h1 := hZ.margin (S.ef z) hz (S.ef (ofs z u)) (by
    rw [norm_ef_sub, hside, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    exact_mod_cast dinf_ofs_self_le z hu) (S.ef x) hcon
  have h2 : Blocks.dinf (ofs z u) x ≤ 10 * S.L ^ (S.mM + n) - 1 := by
    rw [Blocks.dinf_comm]
    nth_rewrite 1 [ofs_vma z x]
    exact dinf_ofs_le' z hu'
  rw [norm_ef_sub, hside, ← mul_assoc, mul_le_mul_iff_of_pos_right ha] at h1
  have h3 : 10 * S.L ^ (S.mM + n) ≤ Blocks.dinf (ofs z u) x := by exact_mod_cast h1
  omega

/-- **A union of cubes of `π_{n+1}` is a union of cubes of `π_n`.** -/
lemma cubeUnion_n (hk : n + 1 ≤ S.k) (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z) :
    IsCubeUnion S (piSide (S := S) S.mM n) Z := by
  obtain ⟨H, hH⟩ := S.L_odd
  have hmn : S.mM + n ≤ S.mT + S.k := by have := S.mM_le; omega
  refine isCubeUnion_refine S (M := 2 * S.L ^ (S.mT + S.k - (S.mM + n))) (H := H) (piSide_pos S.mM n)
    (by have := S.Lpos; positivity) (ellT_eq_piSide S hmn) ?_ hZ
  rw [GridMaps.gridSide_eq_piSide, piSide_eq_a0, piSide_eq_a0, ← hH, ← add_assoc, pow_succ]
  push_cast; ring

/-- **The neighbourhood contains the centres of the cells of its sites.** -/
theorem nearZ_centre (hM : 5 ≤ S.L ^ S.mM) (hk : n + 1 ≤ S.k)
    (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ nearZ S n Z)
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) S.mM n))
    (hxc : S.ef x ∈ cell (piSide (S := S) S.mM n) c) : crd S 0 c ∈ nearZ S n Z := by
  obtain ⟨z, hz, hxz⟩ := hx
  obtain ⟨hh, hP⟩ := cell_nums (S := S) (n := n) hM
  have hmn : S.mM + n ≤ S.mT + S.k := by have := S.mM_le; omega
  have hdN : S.L ^ (S.mM + n) ∣ SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hmn) _
  obtain ⟨b, hbd, hzb, hbox⟩ := boxes_of_cubeUnion (cubeUnion_n hk hZ) hmn hz
  have h1 := (PairTerms.mem_cell_iff_dinf hc x).1 hxc
  have hcb : Blocks.dinf (crd S 0 c) b ≤ 13 * S.L ^ (S.mM + n) - 1 := by
    have t1 := Blocks.dinf_triangle (crd S 0 c) x b
    have t2 := Blocks.dinf_triangle x z b
    rw [Blocks.dinf_comm (crd S 0 c) x] at t1
    omega
  have hcin : Blocks.InLat S.L (S.mM + n) (crd S 0 c) := inLat_of_mem_lat S (by rw [latPt_spec S hc]; exact hc)
  -- the offset is a multiple of the side
  have hdiv : ∀ ν, ((S.L ^ (S.mM + n) : ℕ) : ℤ) ∣ (crd S 0 c ν - b ν).valMinAbs := fun ν => by
    obtain ⟨r, hr⟩ := hcin ν
    obtain ⟨s, hs⟩ := hbd ν
    have e : (((crd S 0 c ν - b ν).valMinAbs : ℤ) : ZMod (SequenceAverages.N0 S)) =
        (((S.L ^ (S.mM + n) : ℕ) * r - (S.L ^ (S.mM + n) : ℕ) * s : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      rw [ZMod.coe_valMinAbs, Int.cast_sub, ← hr, ← hs, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    have h3 := (Int.natCast_dvd_natCast.2 hdN).trans h2
    have h4 : ((S.L ^ (S.mM + n) : ℕ) : ℤ) ∣ (S.L ^ (S.mM + n) : ℕ) * r - (S.L ^ (S.mM + n) : ℕ) * s :=
      dvd_sub (Dvd.intro _ rfl) (Dvd.intro _ rfl)
    exact (dvd_sub_right h4).1 h3
  have hoff : ∀ ν, |(crd S 0 c ν - b ν).valMinAbs| ≤
      ((Blocks.half S.L (S.mM + n) : ℕ) : ℤ) + ((12 * S.L ^ (S.mM + n) - 1 : ℕ) : ℤ) := fun ν => by
    obtain ⟨t, ht⟩ := hdiv ν
    have h2 := dinf_le_iff_vma.1 hcb ν
    have hP0 : (0 : ℤ) < ((S.L ^ (S.mM + n) : ℕ) : ℤ) := by omega
    have h3 : ((S.L ^ (S.mM + n) : ℕ) : ℤ) * |t| < ((S.L ^ (S.mM + n) : ℕ) : ℤ) * 13 := by
      rw [ht, abs_mul, abs_of_pos hP0] at h2; omega
    have h4 : |t| ≤ 12 := by have := lt_of_mul_lt_mul_left h3 hP0.le; omega
    have h5 : ((S.L ^ (S.mM + n) : ℕ) : ℤ) * |t| ≤ ((S.L ^ (S.mM + n) : ℕ) : ℤ) * 12 :=
      mul_le_mul_of_nonneg_left h4 hP0.le
    rw [ht, abs_mul, abs_of_pos hP0]
    omega
  obtain ⟨u, hu, hu'⟩ := exists_clamp hoff
  refine ⟨ofs b u, hbox _ (dinf_ofs_self_le b hu), ?_⟩
  nth_rewrite 1 [ofs_vma b (crd S 0 c)]
  exact dinf_ofs_le' b hu'

/-- **The boxes of the radius `13L^{m_M+n}` about the centres of the cells of `Y` lie in the neighbourhood**, for a union
`Y` of cubes of `π_n` with `Ỹ ⊂ Z`. -/
theorem nearZ_deep (hM : 5 ≤ S.L ^ S.mM) (hk : n + 1 ≤ S.k) {Y : Set (Tor (ellT S.L S.mT))}
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) (hYZ : tilde S (gridSide S (S.L ^ S.mM) n) Y ⊆ Z)
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) S.mM n))
    (hcY : cell (piSide (S := S) S.mM n) c ⊆ Y) {w : Fin 4 → ℤ}
    (hw : ∀ ν, |w ν| ≤ 13 * ((S.L ^ (S.mM + n) : ℕ) : ℤ)) : ofs (crd S 0 c) w ∈ nearZ S n Z := by
  obtain ⟨hh, hP⟩ := cell_nums (S := S) (n := n) hM
  have hmn : S.mM + n ≤ S.mT + S.k := by have := S.mM_le; omega
  have ha := CoreLean.SequenceAverages.a0_pos S
  have hside : gridSide S (S.L ^ S.mM) n = ((S.L ^ (S.mM + n) : ℕ) : ℝ) * SequenceAverages.a0 S := by
    rw [GridMaps.gridSide_eq_piSide, piSide_eq_a0]
  obtain ⟨u, hu, hu'⟩ := exists_clamp (w := w) (A := Blocks.half S.L (S.mM + n) + (S.L ^ (S.mM + n) - 1))
    (B := 12 * S.L ^ (S.mM + n) - 1) fun ν => (hw ν).trans (by omega)
  obtain ⟨t, ht, ht'⟩ := exists_clamp (w := u) (A := Blocks.half S.L (S.mM + n)) (B := S.L ^ (S.mM + n) - 1)
    fun ν => by have := hu ν; push_cast at this ⊢; exact this
  refine ⟨ofs (crd S 0 c) u, hYZ ?_, dinf_ofs_le' _ hu'⟩
  have hy : S.ef (ofs (crd S 0 c) t) ∈ Y := hcY ((PairTerms.mem_cell_iff_dinf hc _).2 (dinf_ofs_self_le _ ht))
  refine mem_tilde_of_near S (M := 2 * S.L ^ (S.mT + S.k - (S.mM + n))) (gridSide_pos S S.mM n)
    (by have := S.Lpos; positivity) (by rw [GridMaps.gridSide_eq_piSide]; exact ellT_eq_piSide S hmn) hY hy ?_
  rw [dist_eq_norm, norm_ef_sub, hside, mul_lt_mul_iff_of_pos_right ha]
  have h1 := dinf_ofs_le' (crd S 0 c) ht'
  have h2 : Blocks.dinf (ofs (crd S 0 c) u) (ofs (crd S 0 c) t) < S.L ^ (S.mM + n) := by omega
  exact_mod_cast h2

end Step

end GridMaps
end CoreLean

end
