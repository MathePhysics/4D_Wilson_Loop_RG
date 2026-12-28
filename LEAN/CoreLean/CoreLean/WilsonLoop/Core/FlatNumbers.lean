module

public import CoreLean.DT2
public import CoreLean.DT3
public import CoreLean.LR3
public import CoreLean.SS4a
public import CoreLean.ShortestExists

/-!
# The numbers of forms with the trivial gauge field

The numbers `eq:shift-domain` and `eq:local-divergence-size` (Core, `BALABAN_CORE.tex`) at the trivial gauge field, as
inequalities at the sites, and their change under a multiplier: a function `T` of the site with values in the linear maps
of the matrices, as `Ad_{g(x)}` in `lem:linear-gauge`(i).

* `Flat1`, `Flat0`, `Flat2`: the numbers of a `1`-form, a `0`-form, and a `2`-form; `flat1_iff`: the bounds
  `FieldBounds` at the trivial gauge field.
* `Mult`: the bounds of a multiplier; `Flat1.mult`, `Flat0.mult`, `Flat2.mult`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedGauge RetainedVariational PairConcrete
  LatticePaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Paths -/

/-- The increment of a function along a path in `W` whose steps change it by at most `ℓ`. -/
theorem norm_pend_sub_le {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] {W : Set (Site n)} {f : Site n → E} {ℓ : ℝ}
    (hf : ∀ κ y, y ∈ W → y + unit n κ ∈ W → ‖f (y + unit n κ) - f y‖ ≤ ℓ) :
    ∀ (γ : List (Bond n)) (x : Site n), Transports.IsPath x γ → (∀ t ∈ γ, t.site ∈ W ∧ t.plus ∈ W) →
      ‖f (Transports.pend x γ) - f x‖ ≤ γ.length * ℓ
  | [], x, _, _ => by simp [Transports.pend]
  | t :: γ, x, hγ, hW => by
    obtain ⟨rfl, hγ⟩ := hγ
    have h1 := norm_pend_sub_le hf γ t.plus hγ fun s hs => hW s (List.mem_cons_of_mem _ hs)
    obtain ⟨t0, t1⟩ := hW t List.mem_cons_self
    have h2 : ‖f t.plus - f t.site‖ ≤ ℓ := by
      obtain ⟨y, κ, s⟩ := t
      cases s with
      | true => exact hf κ y t0 t1
      | false =>
        have e : (Bond.plus ⟨y, κ, false⟩ : Site n) + unit n κ = y := by
          show y - unit n κ + unit n κ = y
          exact sub_add_cancel _ _
        have := hf κ (Bond.plus ⟨y, κ, false⟩) t1 (by rw [e]; exact t0)
        rw [e] at this
        rw [norm_sub_rev]; exact this
    have e : f (Transports.pend t.plus γ) - f t.site =
        (f (Transports.pend t.plus γ) - f t.plus) + (f t.plus - f t.site) := by abel
    show ‖f (Transports.pend t.plus γ) - f t.site‖ ≤ _
    rw [e, List.length_cons]
    push_cast
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}

/-- **The increment between the two sites of a pair** whose box lies in `X`, of a function `f` read with an offset `o` of
the cell: the steps with the ends and their translates by `o` in `X` change it by at most `ℓ`. -/
theorem norm_sub_le_of_box {E : Type*} [NormedAddCommGroup E] (hj : j ≤ S.k) {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    (h0 : (0 : Fin 4 → ℤ) ∈ O) {o : Fin 4 → ℤ} (ho : o ∈ O) {x x' : Site (SequenceAverages.N0 S)}
    (hbox : pairBox S O hO x x' ⊆ X) (hd : Blocks.d1 x x' ≤ S.L ^ j) {f : Site (SequenceAverages.N0 S) → E} {ℓ : ℝ}
    (hf : ∀ κ y, y ∈ fineSet S X → y + unit _ κ ∈ fineSet S X →
      y + (fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ fineSet S X →
      y + unit _ κ + (fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ fineSet S X →
        ‖f (y + unit _ κ) - f y‖ ≤ ℓ) :
    ‖f x' - f x‖ ≤ Blocks.d1 x x' * ℓ := by
  obtain ⟨γ, hγ⟩ := Transports.exists_shortest x x'
  have hL := ladderIn_of_pairBox S hO h0 ho hγ (fourD1_lt S hj hd) hbox
  have h := norm_pend_sub_le (W := {y | y ∈ fineSet S X ∧
    y + (fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ fineSet S X}) (f := f) (ℓ := ℓ)
    (fun κ y h1 h2 => hf κ y h1.1 h2.1 h1.2 h2.2) γ x hγ.1
    fun t ht => ⟨⟨(hL t ht).1, (hL t ht).2.2.1⟩, ⟨(hL t ht).2.1, (hL t ht).2.2.2⟩⟩
  rwa [hγ.2.1, hγ.2.2] at h

/-- The sites of a pair whose box lies in `X`, with their translates by the offsets of the cell, lie in `X`. -/
theorem mem_of_box (hj : j ≤ S.k) {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {o : Fin 4 → ℤ} (ho : o ∈ O)
    {x x' : Site (SequenceAverages.N0 S)} (hbox : pairBox S O hO x x' ⊆ X) (hd : Blocks.d1 x x' ≤ S.L ^ j) :
    x + (fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ fineSet S X ∧
      x' + (fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ fineSet S X :=
  ⟨hbox (pairBox_offset S hO ho (by rw [Transports.d1_self, zero_add]) (fourD1_lt S hj hd)),
    hbox (pairBox_offset S hO ho (by rw [Transports.d1_self, add_zero]) (fourD1_lt S hj hd))⟩

/-! ### The numbers -/

/-- The covariant difference of a component at the trivial gauge field. -/
def dF (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) : Mat :=
  (aC S)⁻¹ • (A ν (x + unit _ μ) - A ν x)

omit [NeZero N] in
lemma gradU_one (A : Form1 N (SequenceAverages.N0 S)) (i : Fin 4 × Fin 4) :
    Transports.gradU (aC S) (fun _ _ => 1) A i = dF S A i.1 i.2 := by
  funext x; simp only [Transports.gradU, Dfw, dF, Ad_one]

/-- **The Hölder bound of a function `f` with cells `O`** on `X` at scale `j`, without transports. -/
def HolderF (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ) (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty)
    (f : Site (SequenceAverages.N0 S) → Mat) (c : ℝ) : Prop :=
  ∀ x x', pairBox S O hO x x' ⊆ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ j →
    ‖f x' - f x‖ ≤ c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β

/-- **The first three numbers of `eq:shift-domain` at the trivial gauge field** are at most `h`. -/
structure Flat1 (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β h : ℝ) (A : Form1 N (SequenceAverages.N0 S)) :
    Prop where
  sup : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, sp S.L S.k j * ‖A ν x‖ ≤ h
  grad : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k j ^ 2 * ‖dF S A μ ν x‖ ≤ h
  holder : ∀ μ ν, HolderF S X j β (squareOffsets μ ν) (squareOffsets_nonempty μ ν) (dF S A μ ν) (h / sp S.L S.k j ^ 2)

/-- **The two numbers of a `0`-form** (`eq:shift-domain`) at the trivial gauge field are at most `h`. -/
structure Flat0 (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β h : ℝ) (ψ : Form0 N (SequenceAverages.N0 S)) :
    Prop where
  sup : ∀ x ∈ fineSet S X, sp S.L S.k j ^ 2 * ‖ψ x‖ ≤ h
  holder : HolderF S X j β siteOffsets siteOffsets_nonempty ψ (h / sp S.L S.k j ^ 2)

/-- **The two numbers of a `2`-form** (`eq:local-divergence-size`) at the trivial gauge field are at most `h`. -/
structure Flat2 (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β h : ℝ) (K : Form2 N (SequenceAverages.N0 S)) :
    Prop where
  sup : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → sp S.L S.k j ^ 2 * ‖K μ ν x‖ ≤ h
  holder : ∀ μ ν, μ ≠ ν →
    HolderF S X j β (squareOffsets μ ν) (squareOffsets_nonempty μ ν) (K μ ν) (h / sp S.L S.k j ^ 2)

section Geometry

omit [NeZero N] in
lemma zero_mem_squareOffsets (μ ν : Fin 4) : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]

omit [NeZero N] in
lemma left_mem_squareOffsets (μ ν : Fin 4) : (Pi.single μ 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]

omit [NeZero N] in
lemma right_mem_squareOffsets (μ ν : Fin 4) : (Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]

omit [NeZero N] in
lemma both_mem_squareOffsets (μ ν : Fin 4) : (Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by
  simp [squareOffsets]

lemma cast_zero_offset (x : Site (SequenceAverages.N0 S)) :
    x + (fun ν => (((0 : Fin 4 → ℤ) ν : ℤ) : ZMod (SequenceAverages.N0 S))) = x := by funext κ; simp

lemma cast_both_offset (μ ν : Fin 4) : (fun κ => ((((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ)) κ : ℤ) :
    ZMod (SequenceAverages.N0 S))) = unit _ μ + unit _ ν := by
  rw [← unit_eq_single, ← unit_eq_single]; funext κ; simp

/-- The two plaquettes of a pair whose box with the cells of a plaquette lies in `X`. -/
theorem plaqIn_of_box (hj : j ≤ S.k) {μ ν : Fin 4} {x x' : Site (SequenceAverages.N0 S)}
    (hbox : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X) (hd : Blocks.d1 x x' ≤ S.L ^ j) :
    PlaqIn (fineSet S X) μ ν x ∧ PlaqIn (fineSet S X) μ ν x' := by
  have h0 := mem_of_box hj (squareOffsets_nonempty μ ν) (zero_mem_squareOffsets μ ν) hbox hd
  have h1 := mem_of_box hj (squareOffsets_nonempty μ ν) (left_mem_squareOffsets μ ν) hbox hd
  have h2 := mem_of_box hj (squareOffsets_nonempty μ ν) (right_mem_squareOffsets μ ν) hbox hd
  have h3 := mem_of_box hj (squareOffsets_nonempty μ ν) (both_mem_squareOffsets μ ν) hbox hd
  rw [cast_zero_offset, cast_zero_offset] at h0
  rw [unit_eq_single] at h1 h2
  rw [cast_both_offset, ← add_assoc, ← add_assoc] at h3
  exact ⟨⟨h0.1, h1.1, h2.1, h3.1⟩, ⟨h0.2, h1.2, h2.2, h3.2⟩⟩

/-- The increment of a function between the sites of such a pair, read on the bonds of the direction `ν`, or at the first
ends `x + e_μ`. -/
theorem norm_sub_le_of_square {E : Type*} [NormedAddCommGroup E] (hj : j ≤ S.k) {μ ν : Fin 4}
    {x x' : Site (SequenceAverages.N0 S)}
    (hbox : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X) (hd : Blocks.d1 x x' ≤ S.L ^ j)
    (ρ : Fin 4) (hρ : ρ = μ ∨ ρ = ν) {f : Site (SequenceAverages.N0 S) → E} {ℓ : ℝ}
    (hf : ∀ κ y, PlaqIn (fineSet S X) κ ρ y → ‖f (y + unit _ κ) - f y‖ ≤ ℓ) :
    ‖f x' - f x‖ ≤ Blocks.d1 x x' * ℓ := by
  have ho : (Pi.single ρ 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by
    rcases hρ with rfl | rfl
    · exact left_mem_squareOffsets _ _
    · exact right_mem_squareOffsets _ _
  refine norm_sub_le_of_box hj (squareOffsets_nonempty μ ν) (zero_mem_squareOffsets μ ν) ho hbox hd
    fun κ y h1 h2 h3 h4 => hf κ y ?_
  rw [unit_eq_single] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Geometry

/-- **The bounds `FieldBounds` at the trivial gauge field** are the inequalities `Flat1`. -/
theorem flat1_iff {β h : ℝ} (hh : 0 ≤ h) {A : Form1 N (SequenceAverages.N0 S)} :
    Flat1 S X j β h A ↔ FieldBounds S X j (fun _ _ => 1) β h A := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hs2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have hol : ∀ γ : List (Bond (SequenceAverages.N0 S)),
      Config.hol (fun _ _ => 1 : Config N (SequenceAverages.N0 S)) γ = 1 := fun γ => by
    unfold Config.hol
    refine List.prod_eq_one fun g hg => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
    unfold Config.val
    split_ifs <;> simp
  have hholder : (∀ μ ν, HolderF S X j β (squareOffsets μ ν) (squareOffsets_nonempty μ ν) (dF S A μ ν)
      (h / sp S.L S.k j ^ 2)) ↔ holderGradOn S X j (fun _ _ => 1) β A ≤ h / sp S.L S.k j ^ 2 := by
    unfold holderGradOn
    rw [holderNormOn_le_iff (div_nonneg hh hs2.le)]
    have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
    have key : ∀ (x x' : Site (SequenceAverages.N0 S)) (r c : ℝ), x ≠ x' →
        (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * r ≤ c ↔ r ≤ c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β) :=
      fun x x' r c hne => by
        have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
        have h1 : 0 < ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := Real.rpow_pos_of_pos (div_pos hd0 hLj) _
        rw [Real.rpow_neg (div_pos hd0 hLj).le, inv_mul_le_iff₀ h1, mul_comm c]
    constructor
    · rintro H ⟨μ, ν⟩ x x' γ hbox hne hd hγ
      rw [hol, Ad_one, gradU_one]
      exact (key x x' _ _ hne).2 (H μ ν x x' hbox hne hd)
    · intro H μ ν x x' hbox hne hd
      obtain ⟨γ, hγ⟩ := Transports.exists_shortest x x'
      have h1 := H (μ, ν) x x' γ hbox hne hd hγ
      rw [hol, Ad_one, gradU_one] at h1
      exact (key x x' _ _ hne).1 h1
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← le_div_iff₀' hs]
      exact (supOn_le_iff (div_nonneg hh hs.le)).2 fun q hq => (le_div_iff₀' hs).2 (h1 q.1 q.2 hq)
    · rw [← le_div_iff₀' hs2]
      refine (supOn_le_iff (div_nonneg hh hs2.le)).2 fun q hq => (le_div_iff₀' hs2).2 ?_
      rw [gradU_one]; exact h2 _ _ _ hq
    · rw [← le_div_iff₀' hs2]; exact hholder.1 h3
  · rintro ⟨h1, h2, h3⟩
    rw [← le_div_iff₀' hs] at h1
    rw [← le_div_iff₀' hs2] at h2 h3
    refine ⟨fun ν x hx => (le_div_iff₀' hs).1 ((supOn_le_iff (div_nonneg hh hs.le)).1 h1 (ν, x) hx),
      fun μ ν x hx => ?_, hholder.2 h3⟩
    have := (supOn_le_iff (div_nonneg hh hs2.le)).1 h2 (μ, ν, x) hx
    rw [gradU_one] at this
    exact (le_div_iff₀' hs2).1 this

/-! ### Multipliers -/

/-- **The bounds of a multiplier** `T` at scale `j` on `X`: the norm at most `τ`, the differences on a bond at most `c` in
the unit `L^{-j}` of the bond, the second differences at most `c` in its square. -/
structure Mult (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (τ c : ℝ)
    (T : Site (SequenceAverages.N0 S) → Mat →L[ℂ] Mat) : Prop where
  norm : ∀ x ∈ fineSet S X, ‖T x‖ ≤ τ
  step : ∀ κ x, x ∈ fineSet S X → x + unit _ κ ∈ fineSet S X → ‖T (x + unit _ κ) - T x‖ ≤ c / (S.L : ℝ) ^ j
  second : ∀ κ ρ x, PlaqIn (fineSet S X) κ ρ x →
    ‖(T (x + unit _ κ + unit _ ρ) - T (x + unit _ κ)) - (T (x + unit _ ρ) - T x)‖ ≤ c / ((S.L : ℝ) ^ j) ^ 2

omit [NeZero N] in
/-- Hölder bounds of a function with a multiplier: the bound of `f` times `τ`, and the supremum times `c`. -/
theorem HolderF.mult (hj : j ≤ S.k) {β : ℝ} (hβ1 : β ≤ 1) {O : Finset (Fin 4 → ℤ)} {hO : O.Nonempty}
    (h0 : (0 : Fin 4 → ℤ) ∈ O) {T : Site (SequenceAverages.N0 S) → Mat →L[ℂ] Mat} {τ c m m' : ℝ} (hT : Mult S X j τ c T)
    (hτ : 0 ≤ τ) (hc : 0 ≤ c) {f : Site (SequenceAverages.N0 S) → Mat} (hf : HolderF S X j β O hO f m)
    (hs : ∀ x x', pairBox S O hO x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ j → ‖f x‖ ≤ m') :
    HolderF S X j β O hO (fun x => T x (f x)) (τ * m + c * m') := by
  intro x x' hbox hne hd
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hx := mem_of_box hj hO h0 hbox hd
  rw [cast_zero_offset, cast_zero_offset] at hx
  have h1 := hf x x' hbox hne hd
  have h2 := norm_sub_le_of_box hj hO h0 h0 hbox hd (f := T) (ℓ := c / (S.L : ℝ) ^ j) fun κ y y1 y2 _ _ => hT.step κ y y1 y2
  set s : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with hsd
  have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
  have hs0 : 0 < s := div_pos hd0 hLj
  have hs1 : s ≤ 1 := (div_le_one hLj).2 (by exact_mod_cast hd)
  have hsβ : s ≤ s ^ β := by
    have := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hβ1
    rwa [Real.rpow_one] at this
  have h3 := hs x x' hbox hd
  have e : T x' (f x') - T x (f x) = T x' (f x' - f x) + (T x' - T x) (f x) := by
    rw [map_sub, ContinuousLinearMap.sub_apply]; abel
  show ‖T x' (f x') - T x (f x)‖ ≤ _
  rw [e]
  have k1 : ‖T x' (f x' - f x)‖ ≤ τ * (m * s ^ β) :=
    ((T x').le_opNorm _).trans (mul_le_mul (hT.norm x' hx.2) h1 (norm_nonneg _) hτ)
  have hcs : (Blocks.d1 x x' : ℝ) * (c / (S.L : ℝ) ^ j) = c * s := by rw [hsd]; ring
  rw [hcs] at h2
  have k2 : ‖(T x' - T x) (f x)‖ ≤ c * s ^ β * m' :=
    ((T x' - T x).le_opNorm _).trans (mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hsβ hc)) h3 (norm_nonneg _)
      (mul_nonneg hc (Real.rpow_nonneg hs0.le _)))
  exact ((norm_add_le _ _).trans (add_le_add k1 k2)).trans_eq (by ring)

omit [NeZero N] in
/-- **The numbers of `Tψ`** for a `0`-form. -/
theorem Flat0.mult (hj : j ≤ S.k) {β h τ c : ℝ} (hβ1 : β ≤ 1) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hh : 0 ≤ h)
    {T : Site (SequenceAverages.N0 S) → Mat →L[ℂ] Mat} (hT : Mult S X j τ c T) {ψ : Form0 N (SequenceAverages.N0 S)}
    (hψ : Flat0 S X j β h ψ) : Flat0 S X j β ((τ + c) * h) fun x => T x (ψ x) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hs2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have h0 : (0 : Fin 4 → ℤ) ∈ siteOffsets := by simp [siteOffsets]
  refine ⟨fun x hx => ?_, ?_⟩
  · have h1 : ‖T x (ψ x)‖ ≤ τ * ‖ψ x‖ := ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT.norm x hx) (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 hs2.le
    have h3 := mul_le_mul_of_nonneg_left (hψ.sup x hx) hτ
    have h4 := mul_nonneg hc hh
    linarith only [h2, h3, h4]
  · have := HolderF.mult hj hβ1 h0 hT hτ hc hψ.holder (m' := h / sp S.L S.k j ^ 2) fun x x' hbox hd => by
      have hx := (mem_of_box hj siteOffsets_nonempty h0 hbox hd).1
      rw [cast_zero_offset] at hx
      exact (le_div_iff₀' hs2).2 (hψ.sup x hx)
    have e : (τ + c) * h / sp S.L S.k j ^ 2 = τ * (h / sp S.L S.k j ^ 2) + c * (h / sp S.L S.k j ^ 2) := by ring
    rw [e]; exact this

omit [NeZero N] in
/-- **The numbers of `TK`** for a `2`-form. -/
theorem Flat2.mult (hj : j ≤ S.k) {β h τ c : ℝ} (hβ1 : β ≤ 1) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hh : 0 ≤ h)
    {T : Site (SequenceAverages.N0 S) → Mat →L[ℂ] Mat} (hT : Mult S X j τ c T) {K : Form2 N (SequenceAverages.N0 S)}
    (hK : Flat2 S X j β h K) : Flat2 S X j β ((τ + c) * h) fun μ ν x => T x (K μ ν x) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hs2 : 0 < sp S.L S.k j ^ 2 := by positivity
  refine ⟨fun μ ν x hμν hx => ?_, fun μ ν hμν => ?_⟩
  · have h1 : ‖T x (K μ ν x)‖ ≤ τ * ‖K μ ν x‖ :=
      ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT.norm x hx.1) (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 hs2.le
    have h3 := mul_le_mul_of_nonneg_left (hK.sup μ ν x hμν hx) hτ
    have h4 := mul_nonneg hc hh
    linarith only [h2, h3, h4]
  · have := HolderF.mult hj hβ1 (zero_mem_squareOffsets μ ν) hT hτ hc (hK.holder μ ν hμν)
      (m' := h / sp S.L S.k j ^ 2) fun x x' hbox hd =>
        (le_div_iff₀' hs2).2 (hK.sup μ ν x hμν (plaqIn_of_box hj hbox hd).1)
    have e : (τ + c) * h / sp S.L S.k j ^ 2 = τ * (h / sp S.L S.k j ^ 2) + c * (h / sp S.L S.k j ^ 2) := by ring
    rw [e]; exact this

omit [NeZero N] in
/-- **The numbers of `T𝐀`** for a `1`-form, `(T𝐀)(b) = T(b₋)𝐀(b)`. -/
theorem Flat1.mult (hj : j ≤ S.k) {β h τ c : ℝ} (hβ1 : β ≤ 1) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hh : 0 ≤ h)
    {T : Site (SequenceAverages.N0 S) → Mat →L[ℂ] Mat} (hT : Mult S X j τ c T) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : Flat1 S X j β h A) : Flat1 S X j β ((τ + 3 * c) * h) fun ν x => T x (A ν x) := by
  have ha := a0_pos S
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hs2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have haLj : a0 S * (S.L : ℝ) ^ j = sp S.L S.k j := by simp only [sp, a0]; ring
  have na : ∀ M : Mat, ‖(aC S)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := fun M => by
    rw [norm_smul, norm_inv]
    show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ = _
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hch := mul_nonneg hc hh
  have hsupA : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, ‖A ν x‖ ≤ h / sp S.L S.k j := fun ν x hx =>
    (le_div_iff₀' hs).2 (hA.sup ν x hx)
  have hgradA : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → ‖dF S A μ ν x‖ ≤ h / sp S.L S.k j ^ 2 := fun μ ν x hx =>
    (le_div_iff₀' hs2).2 (hA.grad μ ν x hx)
  have hstepA : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → ‖A ν (x + unit _ μ) - A ν x‖ ≤ a0 S * (h / sp S.L S.k j ^ 2) :=
    fun μ ν x hx => by
      have h1 := hgradA μ ν x hx
      rw [dF, na, inv_mul_le_iff₀ ha] at h1
      exact h1
  -- Leibniz's rule
  set dT : Fin 4 → Site (SequenceAverages.N0 S) → Mat →L[ℂ] Mat := fun μ x => (aC S)⁻¹ • (T (x + unit _ μ) - T x) with hdT
  have naT : ∀ M : Mat →L[ℂ] Mat, ‖(aC S)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := fun M => by
    rw [norm_smul, norm_inv]
    show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ = _
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hLeib : ∀ μ ν x, dF S (fun ν x => T x (A ν x)) μ ν x = T (x + unit _ μ) (dF S A μ ν x) + dT μ x (A ν x) :=
    fun μ ν x => by
      simp only [dF, hdT, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, map_smul, map_sub]
      rw [← smul_add]; congr 1; abel
  have hdTn : ∀ μ x, x ∈ fineSet S X → x + unit _ μ ∈ fineSet S X → ‖dT μ x‖ ≤ c / sp S.L S.k j := fun μ x h1 h2 => by
    rw [hdT, naT, inv_mul_le_iff₀ ha]
    refine (hT.step μ x h1 h2).trans_eq ?_
    rw [← haLj]; field_simp
  refine ⟨fun ν x hx => ?_, fun μ ν x hx => ?_, fun μ ν x x' hbox hne hd => ?_⟩
  · have h1 : ‖T x (A ν x)‖ ≤ τ * ‖A ν x‖ :=
      ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT.norm x hx.1) (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    have h3 := mul_le_mul_of_nonneg_left (hA.sup ν x hx) hτ
    linarith only [h2, h3, hch]
  · rw [hLeib]
    have h1 : ‖T (x + unit _ μ) (dF S A μ ν x)‖ ≤ τ * (h / sp S.L S.k j ^ 2) :=
      ((T _).le_opNorm _).trans (mul_le_mul (hT.norm _ hx.2.1) (hgradA μ ν x hx) (norm_nonneg _) hτ)
    have h2 : ‖dT μ x (A ν x)‖ ≤ c / sp S.L S.k j * (h / sp S.L S.k j) :=
      ((dT μ x).le_opNorm _).trans (mul_le_mul (hdTn μ x hx.1 hx.2.1) (hsupA ν x ⟨hx.1, hx.2.2.1⟩) (norm_nonneg _)
        (div_nonneg hc hs.le))
    have h3 := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hs2.le
    refine h3.trans ?_
    have e : sp S.L S.k j ^ 2 * (τ * (h / sp S.L S.k j ^ 2) + c / sp S.L S.k j * (h / sp S.L S.k j)) = τ * h + c * h := by
      field_simp
    rw [e]; linarith only [hch]
  · obtain ⟨px, px'⟩ := plaqIn_of_box hj hbox hd
    have h1 := hA.holder μ ν x x' hbox hne hd
    -- the increments of `T(· + e_μ)`, of `A_ν`, and of `dT`
    have h2 := norm_sub_le_of_square hj hbox hd μ (Or.inl rfl) (f := fun y => T (y + unit _ μ)) (ℓ := c / (S.L : ℝ) ^ j)
      fun κ y hy => by
        have e : y + unit _ κ + unit _ μ = y + unit _ μ + unit _ κ := by abel
        show ‖T (y + unit _ κ + unit _ μ) - T (y + unit _ μ)‖ ≤ _
        rw [e]
        exact hT.step κ (y + unit _ μ) hy.2.2.1 (by rw [← e]; exact hy.2.2.2)
    have h3 := norm_sub_le_of_square hj hbox hd ν (Or.inr rfl) (f := A ν) (ℓ := a0 S * (h / sp S.L S.k j ^ 2))
      fun κ y hy => hstepA κ ν y hy
    have h4 := norm_sub_le_of_square hj hbox hd μ (Or.inl rfl) (f := dT μ) (ℓ := (a0 S)⁻¹ * (c / ((S.L : ℝ) ^ j) ^ 2))
      fun κ y hy => by
        have e : dT μ (y + unit _ κ) - dT μ y = (aC S)⁻¹ • ((T (y + unit _ κ + unit _ μ) - T (y + unit _ κ)) -
          (T (y + unit _ μ) - T y)) := by rw [hdT]; exact (smul_sub _ _ _).symm
        rw [e, naT]
        exact mul_le_mul_of_nonneg_left (hT.second κ μ y hy) (inv_nonneg.2 ha.le)
    set s : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with hsd
    have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
    have hs0 : 0 < s := div_pos hd0 hLj
    have hs1 : s ≤ 1 := (div_le_one hLj).2 (by exact_mod_cast hd)
    have hsβ : s ≤ s ^ β := by
      have := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hβ1
      rwa [Real.rpow_one] at this
    have hsβ0 : 0 ≤ s ^ β := Real.rpow_nonneg hs0.le _
    set m : ℝ := h / sp S.L S.k j ^ 2 with hm
    have hm0 : 0 ≤ m := div_nonneg hh hs2.le
    rw [hLeib, hLeib]
    have e : T (x' + unit _ μ) (dF S A μ ν x') + dT μ x' (A ν x') - (T (x + unit _ μ) (dF S A μ ν x) + dT μ x (A ν x)) =
        T (x' + unit _ μ) (dF S A μ ν x' - dF S A μ ν x) + (T (x' + unit _ μ) - T (x + unit _ μ)) (dF S A μ ν x) +
          dT μ x' (A ν x' - A ν x) + (dT μ x' - dT μ x) (A ν x) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [e]
    have k1 : ‖T (x' + unit _ μ) (dF S A μ ν x' - dF S A μ ν x)‖ ≤ τ * (m * s ^ β) :=
      ((T _).le_opNorm _).trans (mul_le_mul (hT.norm _ px'.2.1) h1 (norm_nonneg _) hτ)
    have k2 : ‖(T (x' + unit _ μ) - T (x + unit _ μ)) (dF S A μ ν x)‖ ≤ c * s * m := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h2.trans_eq ?_) (hgradA μ ν x px) (norm_nonneg _)
        (mul_nonneg hc hs0.le))
      rw [hsd]; ring
    have k3 : ‖dT μ x' (A ν x' - A ν x)‖ ≤ c * s * m := by
      refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hdTn μ x' px'.1 px'.2.1) h3 (norm_nonneg _)
        (div_nonneg hc hs.le))).trans_eq ?_
      rw [hsd, ← haLj]; field_simp
    have k4 : ‖(dT μ x' - dT μ x) (A ν x)‖ ≤ c * s * m := by
      refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h4 (hsupA ν x ⟨px.1, px.2.2.1⟩) (norm_nonneg _)
        (by positivity))).trans_eq ?_
      rw [hsd, hm, ← haLj]; field_simp
    have k5 : c * s * m ≤ c * m * s ^ β := by
      have := mul_le_mul_of_nonneg_left hsβ (mul_nonneg hc hm0)
      linarith only [this]
    refine norm_add₄_le.trans ?_
    have e2 : (τ + 3 * c) * h / sp S.L S.k j ^ 2 * s ^ β = τ * (m * s ^ β) + 3 * (c * m * s ^ β) := by rw [hm]; ring
    rw [e2]
    linarith only [k1, k2, k3, k4, k5]

end CoreLean.WilsonLoop

end
