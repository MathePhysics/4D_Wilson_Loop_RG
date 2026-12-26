module

public import CoreLean.GridHess
public import CoreLean.WilsonLoop.Core.UnitTransportTransfer

/-!
# The gauge-fixing form is one function of the data on a box

Core `def:unit-form`(i), `eq:unit-gauge-fixing`, `prop:relative-average`(viii) ("One function for
all scales"); Supplement `S-sec:symbols` ("Symbols").  The gauge-fixing form of the unit lattice,
`𝐆^{(2)}(B, B') = Σ_y Σ_{x ≠ y} tr B̃(y, x) B̃'(y, x)` (`unitGaugeForm`), is a sum over the sites
`y` of the block lattice of products of the linear parts `B ↦ B̃(y, x)` of the transports of the
blocks, and each of them reads the configuration and the form on the box `[-L/2, 3L/2]⁴` of `L y`
only (`unitTransportLin_apply_eq_of_agree`).  So when the first form is carried by a box of radius
`r` about `L s`, only the sites `y` within `ρ` of `s` contribute, `L ρ ≥ r + 3⌊L/2⌋ + 1`
(`abs_valMinAbs_sub_le_of_ofs_scaleSite_eq`), and the form is one function of the configuration and
the two forms on the box of radius `R = L ρ + 3⌊L/2⌋ + 1` about `L s`, on every torus whose block
lattice has more than `2ρ` sites per side (`unitGaugeForm_univ_eq_of_agree`).  This is what makes
the operator of the gauge-fixing term a bond-local stencil in the fine field, with the coefficients
of one reference torus.

## Main statements

* `unitTransportLin_apply_eq_of_agree`: `B̃(y, x) = B̃'(y', x)` for data which agree on the boxes.
* `unitTransportLin_apply_eq_zero_of_forall_inR`: `B̃(y, x) = 0` for a form which vanishes on the
  box of `L y`.
* `abs_valMinAbs_sub_le_of_ofs_scaleSite_eq`: the sites of the block lattice whose boxes meet a box
  of radius `r` about `L s` lie within `ρ` of `s`.
* `unitGaugeForm_univ_eq_of_agree`: **the gauge-fixing form is one function of the data on a box**.

## References

* Core (`BALABAN_CORE.tex`) `def:group-mean`, `def:unit-form`(i), `eq:unit-gauge-fixing`,
  `prop:relative-average`(viii).
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open RelativeAverage LatticePaths GridMaps

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {L m m' : ℕ} [NeZero (L * m)] [NeZero (L * m')]

/-- **`B̃(y, x)` is one function of the configuration and the form on the box of `L y`** (Core
`def:unit-form`(i), `prop:relative-average`(viii)): for odd `L`, on two tori of at least two blocks
per side, if the configurations and the forms agree on the boxes `[-L/2, 3L/2]⁴` from `L y` and
`L y'` (`RelativeAverage.Agree`), then `B̃(y, x) = B̃'(y', x)`
(`unitTransportLin_apply_eq_of_forall_inR`). -/
theorem unitTransportLin_apply_eq_of_agree (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {V : Config N (L * m)} {V' : Config N (L * m')} {B : Form1 N (L * m)}
    {B' : Form1 N (L * m')} {y : Site m} {y' : Site m'}
    (h : Agree (L / 2) V B (scaleSite L y) V' B' (scaleSite L y')) (x : blockPts L) :
    unitTransportLin L V y x B = unitTransportLin L V' y' x B' := by
  rw [unitTransportLin_apply_eq_of_forall_inR hL hm hm' (fun v hv ν ↦ (h v hv ν).1) x B,
    unitTransportLin_apply_eq_of_forall_inR hL hm' hm' (V' := V') (y' := y') (fun _ _ _ ↦ rfl) x B']
  congr 1
  funext ν z
  rw [boxTransport_apply, boxTransport_apply]
  split
  · exact (h _ ‹_› ν).2
  · rfl

omit [NeZero (L * m')] in
/-- **`B̃(y, x)` vanishes at a form which vanishes on the box of `L y`** (Core `def:unit-form`(i)):
the linear part of the transport reads the form on the box `[-L/2, 3L/2]⁴` only
(`unitTransportLin_apply_eq_of_agree`). -/
theorem unitTransportLin_apply_eq_zero_of_forall_inR (hL : Odd L) (hm : 2 ≤ m)
    {V : Config N (L * m)} {B : Form1 N (L * m)} {y : Site m}
    (hB : ∀ v, InR (L / 2) v → ∀ ν, B ν (ofs (scaleSite L y) v) = 0) (x : blockPts L) :
    unitTransportLin L V y x B = 0 := by
  rw [unitTransportLin_apply_eq_of_agree hL hm hm (V' := V) (B' := 0) (y' := y)
    (fun v hv ν ↦ ⟨rfl, hB v hv ν⟩) x, map_zero]

omit [NeZero (L * m)] [NeZero (L * m')] in
/-- **The sites of the block lattice whose boxes meet a box about `L s` are near `s`**: if a point
at the offset `v` of the box `[-L/2, 3L/2]⁴` from `L y` (`RelativeAverage.InR`) is a point at an
offset `w`, `|w| ≤ r`, from `L s`, then `y` lies within `ρ` of `s`, for `L ρ ≥ r + 3⌊L/2⌋ + 1` on a
block lattice of more than `2ρ` sites per side: the offset of `L y` from `L s` is `w - v`, which is
smaller than half the side of the torus. -/
theorem abs_valMinAbs_sub_le_of_ofs_scaleSite_eq [NeZero m] (hL : 0 < L) {r ρ : ℕ}
    (hρ : r + 3 * (L / 2) + 1 ≤ L * ρ) (hρm : 2 * ρ < m) {s y : Site m} {v w : Fin 4 → ℤ}
    (hv : InR (L / 2) v) (hw : ∀ i, |w i| ≤ r)
    (h : ofs (scaleSite L y) v = ofs (scaleSite L s) w) (i : Fin 4) :
    |(y i - s i).valMinAbs| ≤ ρ := by
  have : NeZero (L * m) := ⟨Nat.mul_ne_zero hL.ne' (NeZero.ne m)⟩
  set d := (y i - s i).valMinAbs
  have hy : ofs (scaleSite L y) v = ofs (scaleSite L s) fun μ ↦
      L * (y μ - s μ).valMinAbs + v μ := by
    conv_lhs => rw [ofs_vma s y]
    exact ofs_scaleSite_ofs L s _ v
  rw [hy] at h
  have hi := congrFun h i
  simp only [ofs, Pi.add_apply, add_right_inj] at hi
  have hdvd : ((L * m : ℕ) : ℤ) ∣ L * d + v i - w i := by
    have hi' : ((L * d + v i : ℤ) : ZMod (L * m)) = (w i : ZMod (L * m)) := hi
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hi', sub_self]
  have hd : d.natAbs ≤ m / 2 := ZMod.natAbs_valMinAbs_le _
  have hvi := hv i
  have hwi := hw i
  have hL' := hL
  -- the offset `L d + v - w` is smaller than the side `L m` of the torus, hence zero
  have hlt : |L * d + v i - w i| < ((L * m : ℕ) : ℤ) := by
    have hd' : |d| ≤ ((m / 2 : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hd
    have hLd : |(L : ℤ) * d| ≤ L * ((m / 2 : ℕ) : ℤ) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hd' (by positivity)
    have hm2 : (L : ℤ) * ((m / 2 : ℕ) : ℤ) + L * ρ < L * m := by
      have : m / 2 + ρ < m := by omega
      have := Nat.mul_lt_mul_of_pos_left this hL'
      push_cast [Nat.mul_add] at this ⊢
      linarith
    have hρ' : (r : ℤ) + 3 * ((L / 2 : ℕ) : ℤ) + 1 ≤ L * ρ := by exact_mod_cast hρ
    have hvw : |v i - w i| ≤ (r : ℤ) + 3 * ((L / 2 : ℕ) : ℤ) + 1 := by
      rw [abs_le] at hwi ⊢
      constructor <;> linarith [hvi.1, hvi.2]
    calc |L * d + v i - w i| = |L * d + (v i - w i)| := by ring_nf
      _ ≤ |(L : ℤ) * d| + |v i - w i| := abs_add_le _ _
      _ < ((L * m : ℕ) : ℤ) := by push_cast; linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  -- so `L d = w - v`, of size at most `r + 3⌊L/2⌋ + 1 ≤ L ρ`
  have hLd : (L : ℤ) * |d| ≤ L * ρ := by
    have e : (L : ℤ) * d = w i - v i := by linarith
    have hρ' : (r : ℤ) + 3 * ((L / 2 : ℕ) : ℤ) + 1 ≤ L * ρ := by exact_mod_cast hρ
    have h' : |(L : ℤ) * d| ≤ L * ρ := by
      rw [e, abs_le]
      rw [abs_le] at hwi
      constructor <;> linarith [hvi.1, hvi.2]
    rwa [abs_mul, Nat.abs_cast] at h'
  exact le_of_mul_le_mul_left hLd (by exact_mod_cast hL')

/-- **The gauge-fixing form is one function of the data on a box** (Core `def:unit-form`(i),
`eq:unit-gauge-fixing`, `prop:relative-average`(viii); Supplement `S-sec:symbols`, "Symbols"): for
odd `L`, let the form `B₁` be carried by the box of radius `r` about `L s`, and `B₁'` by that about
`L s'`, and let the configurations and the forms agree on the boxes of radius
`R ≥ L ρ + 3⌊L/2⌋ + 1` about `L s` and `L s'` (`GridMaps.AgreeOn`), with `L ρ ≥ r + 3⌊L/2⌋ + 1` and
more than `2ρ` sites per side on both block lattices.  Then the gauge-fixing forms on all the sites
(`unitGaugeForm`) take the same value at `(B₁, B)` and at `(B₁', B')`: only the sites within `ρ` of
`s` and `s'` contribute (`abs_valMinAbs_sub_le_of_ofs_scaleSite_eq`), and at corresponding sites
the linear parts of the transports agree (`unitTransportLin_apply_eq_of_agree`). -/
theorem unitGaugeForm_univ_eq_of_agree [NeZero m] [NeZero m'] (hL : Odd L) {r ρ R : ℕ}
    (hρ : r + 3 * (L / 2) + 1 ≤ L * ρ) (hR : L * ρ + 3 * (L / 2) + 1 ≤ R) (hρm : 2 * ρ < m)
    (hρm' : 2 * ρ < m') {V : Config N (L * m)} {V' : Config N (L * m')}
    {B₁ B : Form1 N (L * m)} {B₁' B' : Form1 N (L * m')} {s : Site m} {s' : Site m'}
    (hV : AgreeOn V V' (scaleSite L s) (scaleSite L s') R)
    (hB₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ R) → ∀ ν,
      B₁' ν (ofs (scaleSite L s') v) = B₁ ν (ofs (scaleSite L s) v))
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ R) → ∀ ν,
      B' ν (ofs (scaleSite L s') v) = B ν (ofs (scaleSite L s) v))
    (hs : ∀ ν z, B₁ ν z ≠ 0 → ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ r) ∧ z = ofs (scaleSite L s) w)
    (hs' : ∀ ν z, B₁' ν z ≠ 0 → ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ r) ∧ z = ofs (scaleSite L s') w) :
    unitGaugeForm L V' Finset.univ B₁' B' = unitGaugeForm L V Finset.univ B₁ B := by
  have hρ1 : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h | h
    · rw [h, mul_zero] at hρ
      omega
    · exact h
  have hm : 2 ≤ m := by omega
  have hm' : 2 ≤ m' := by omega
  -- the sites whose terms do not vanish lie within `ρ` of the base point
  have support {k : ℕ} [NeZero k] [NeZero (L * k)] (hρk : 2 * ρ < k) {V : Config N (L * k)}
      {B₁ B : Form1 N (L * k)} {s : Site k}
      (hs : ∀ ν z, B₁ ν z ≠ 0 → ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ r) ∧ z = ofs (scaleSite L s) w)
      (y : Site k)
      (hy : ∑ x ∈ blockPtsNonCentre L,
        ntr (unitTransportLin L V y x B₁ * unitTransportLin L V y x B) ≠ 0) (i : Fin 4) :
      |(y i - s i).valMinAbs| ≤ (ρ : ℤ) := by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hx₁ : unitTransportLin L V y x B₁ ≠ 0 := fun h ↦ hx (by simp [h, ntr])
    by_contra hfar
    refine hx₁ (unitTransportLin_apply_eq_zero_of_forall_inR hL (by omega) (fun v hv ν ↦ ?_) x)
    by_contra hne
    obtain ⟨w, hw, he⟩ := hs ν _ hne
    exact hfar (abs_valMinAbs_sub_le_of_ofs_scaleSite_eq hL.pos hρ hρk hv hw he i)
  rw [unitGaugeForm_apply, unitGaugeForm_apply]
  refine sum_box_agree s s' ρ (by exact_mod_cast hρm) (by exact_mod_cast hρm') _ _
    (support hρm hs) (support hρm' hs') fun o ho ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  -- at corresponding sites the data agree on the boxes of the transports
  have hA {E : Form1 N (L * m)} {E' : Form1 N (L * m')}
      (hE : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ R) → ∀ ν, E' ν (ofs (scaleSite L s') v) =
        E ν (ofs (scaleSite L s) v)) :
      Agree (L / 2) V E (scaleSite L (ofs s o)) V' E' (scaleSite L (ofs s' o)) := by
    intro v hv ν
    have hb : ∀ i, |(L : ℤ) * o i + v i| ≤ R := fun i ↦ by
      have hoi := ho i
      have hvi := hv i
      have hR' : (L : ℤ) * ρ + 3 * ((L / 2 : ℕ) : ℤ) + 1 ≤ R := by exact_mod_cast hR
      have hLo : |(L : ℤ) * o i| ≤ L * ρ := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left hoi (by positivity)
      rw [abs_le] at hLo ⊢
      constructor <;> linarith [hvi.1, hvi.2]
    rw [ofs_scaleSite_ofs, ofs_scaleSite_ofs]
    exact ⟨(hV _ hb ν).symm, (hE _ hb ν).symm⟩
  rw [unitTransportLin_apply_eq_of_agree hL hm hm' (hA hB₁) x,
    unitTransportLin_apply_eq_of_agree hL hm hm' (hA hB) x]

end CoreLean.WilsonLoop
