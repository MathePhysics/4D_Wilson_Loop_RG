module

public import CoreLean.PairTerms1
public import CoreLean.DomainSum
public import CoreLean.RetainedRegularTerms

@[expose] public section

/-! # `lem:pair-terms`(i): the sets `X_c`

BALABAN_CORE.tex, `lem:pair-terms`: "For a bond `c` of `T^{(n+1)}` let `X_c` be the union of the cubes of `π_{n+1}` which
contain a point at an `ℓ^∞`-distance of at most `Ma_n` from `c₋`." (i): "`X_c` is a polymer of at most `2⁴` cubes with
`d_{n+1}(X_c) ≤ 15`." Proof: "In each coordinate the points within the distance `Ma_n` of `c₋` form a closed interval of
the length `2Ma_n`, which is less than the side `LMa_n` of the cubes of `π_{n+1}`. Such an interval meets at most two of
the closed intervals of the grid, and these are consecutive […]. So `X_c` is the product of one or two consecutive
intervals of the grid in each coordinate, at most `2⁴` cubes, any two of which are joined by a chain of cubes of `X_c`
which share walls, one coordinate being changed at a time. For a connected union `X` of cubes […] `d(X) ≤ #(X) - 1`
[…]. Hence `d_{n+1}(X_c) ≤ 15`."

The argument is made on a torus `Tor p` with the grid of the side `s`, `p = Ks`, `K` even (`K = 2L^{m_𝕋+k-m_M-n-1}`),
and a radius `r` with `4r ≤ s` (`r = Ma_n = s/L`).
* One coordinate (`coord_card_le_two`): the lattice points within `s/2 + r` of a point are at most two. Two distinct ones
  differ by `±s` (their difference is a lattice point of norm at most `s + 2r ≤ 3s/2`, `latC_small_iff`), and for three
  distinct ones the three differences `ε₁s`, `ε₂s`, `ε₃s` would satisfy `(ε₁ + ε₂ - ε₃)s = 0` on the circle, an odd
  multiple of `s` being a multiple of the period `Ks` with `K` even (`coe_mul_eq_zero_iff`).
* A lattice point `d` is the centre of a cube which contains a point within `r` of `x` if and only if each coordinate of
  `d` is within `s/2 + r` of that of `x` (`mem_near_iff`; the point is obtained coordinate by coordinate by clamping,
  `exists_between`).
* Hence the centres are at most `2⁴` (`near_card_le`, an injection into the product of the sets of the coordinates), and
  any two are joined by changing one coordinate at a time, the changed coordinates differing by `0` or `±s`
  (`near_chain`), so that the union is a domain of the grid (`near_gdom`).
* For the sequence: `Xc` (the set `X_c`), `Xc_ball` (the ball of the radius `Ma_n` about `c₋` lies in `X_c`),
  `Xc_isLocDomain` (`X_c` is a polymer of `π_{n+1}`), `Xc_card` (`#(cubes) ≤ 16`), `Xc_linearSize` (`d_{n+1}(X_c) ≤ 15`,
  `size_le_card_sub_one`), and `linearSize_le_card` (`d_j(X) ≤ #(X) - 1` for every domain of `𝐃_j` which is not empty,
  with `#(X)` the number of the centres of the cubes of `X`). -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices RetainedSmallField

/-! ### One coordinate -/

section Coord

variable {p s r : ℝ} {K : ℕ}

/-- **Clamping**: a point within `s/2 + r` of `x` lies within `s/2` of a point within `r` of `x`. -/
lemma exists_between (hs : 0 ≤ s) (_hr : 0 ≤ r) {d x : AddCircle p} (h : ‖x - d‖ ≤ s / 2 + r) :
    ∃ y : AddCircle p, ‖y - d‖ ≤ s / 2 ∧ ‖y - x‖ ≤ r := by
  obtain ⟨v, hv, hvn⟩ := exists_rep (x - d)
  set v' := max (-(s / 2)) (min v (s / 2)) with hv'
  refine ⟨d + (v' : AddCircle p), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    refine (norm_coe_le v').trans ?_
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_right _ _)
  · have e : d + (v' : AddCircle p) - x = ((v' - v : ℝ) : AddCircle p) := by
      have hx : x = d + (v : AddCircle p) := by rw [← hv]; abel
      rw [hx, AddCircle.coe_sub]; abel
    rw [e]
    refine (norm_coe_le _).trans ?_
    rw [← hvn] at h
    rw [abs_le] at h ⊢
    obtain ⟨h1, h2⟩ := h
    constructor
    · rcases le_total v (s / 2) with hv1 | hv1
      · rw [min_eq_left hv1] at hv'
        rcases le_total (-(s / 2)) v with hv2 | hv2
        · rw [max_eq_right hv2] at hv'; rw [hv']; linarith
        · rw [max_eq_left hv2] at hv'; rw [hv']; linarith
      · rw [min_eq_right hv1, max_eq_right (by linarith)] at hv'; rw [hv']; linarith
    · rcases le_total v (s / 2) with hv1 | hv1
      · rw [min_eq_left hv1] at hv'
        rcases le_total (-(s / 2)) v with hv2 | hv2
        · rw [max_eq_right hv2] at hv'; rw [hv']; linarith
        · rw [max_eq_left hv2] at hv'; rw [hv']; linarith
      · rw [min_eq_right hv1, max_eq_right (by linarith)] at hv'; rw [hv']; linarith

/-- **Two lattice points within `s/2 + r` of a point differ by `0` or `±s`.** -/
lemma near_sub_eq (hs : 0 < s) (hp : p = K * s) (hK : 0 < K) (_hr : 0 ≤ r) (hr4 : 4 * r ≤ s) {x t t' : AddCircle p}
    (ht : t ∈ LatC p s) (ht' : t' ∈ LatC p s) (hx : ‖t - x‖ ≤ s / 2 + r) (hx' : ‖t' - x‖ ≤ s / 2 + r) :
    ∃ j : ℤ, |j| ≤ 1 ∧ t - t' = (((j : ℝ) * s : ℝ) : AddCircle p) := by
  have hn : ‖t - t'‖ ≤ ((2 * 1 + 1 : ℕ) : ℝ) * s / 2 := by
    have := norm_sub_le (t - x) (t' - x)
    rw [sub_sub_sub_cancel_right] at this
    push_cast
    linarith
  exact (latC_small_iff hs hK hp 1).1 ⟨latC_sub ht ht', hn⟩

/-- **At most two lattice points lie within `s/2 + r` of a point**, for `p = Ks` with `K` even. -/
lemma coord_card_le_two (hs : 0 < s) (hp : p = K * s) (hK : 0 < K) (hKe : Even K) (hr : 0 ≤ r) (hr4 : 4 * r ≤ s)
    (x : AddCircle p) (D : Finset (AddCircle p)) (hD : ∀ t ∈ D, t ∈ LatC p s ∧ ‖t - x‖ ≤ s / 2 + r) :
    D.card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
  have hpm : ∀ {t t' : AddCircle p}, t ∈ D → t' ∈ D → t ≠ t' →
      ∃ j : ℤ, (j = 1 ∨ j = -1) ∧ t - t' = (((j : ℝ) * s : ℝ) : AddCircle p) := by
    intro t t' ht ht' hne
    obtain ⟨j, hj, hjt⟩ := near_sub_eq hs hp hK hr hr4 (hD t ht).1 (hD t' ht').1 (hD t ht).2 (hD t' ht').2
    refine ⟨j, ?_, hjt⟩
    have : j ≠ 0 := by
      rintro rfl
      apply hne
      rw [← sub_eq_zero, hjt]
      simp
    rw [abs_le] at hj
    omega
  obtain ⟨j₁, hj₁, e₁⟩ := hpm ha hb hab
  obtain ⟨j₂, hj₂, e₂⟩ := hpm hb hc' hbc
  obtain ⟨j₃, hj₃, e₃⟩ := hpm ha hc' hac
  have hsum : ((((j₁ + j₂ - j₃ : ℤ) : ℝ) * s : ℝ) : AddCircle p) = 0 := by
    have e : (((j₁ + j₂ - j₃ : ℤ) : ℝ) * s : ℝ) = (j₁ : ℝ) * s + (j₂ : ℝ) * s - (j₃ : ℝ) * s := by
      push_cast; ring
    rw [e, AddCircle.coe_sub, AddCircle.coe_add, ← e₁, ← e₂, ← e₃]
    abel
  have hdvd := (coe_mul_eq_zero_iff hs hp _).1 hsum
  obtain ⟨k, hk⟩ := hKe
  have h2 : (2 : ℤ) ∣ j₁ + j₂ - j₃ := by
    rcases hdvd with ⟨m, hm⟩
    exact ⟨k * m, by rw [hm]; push_cast [hk]; ring⟩
  omega

end Coord

/-! ### The torus -/

section Torus

variable {p s r : ℝ} {K : ℕ}

/-- The centres of the cubes of the grid of the side `s` which contain a point within `r` of `x`. -/
def nearCentres (p s r : ℝ) (x : Tor p) : Set (Tor p) :=
  {d | d ∈ Lat p s ∧ ∃ y ∈ cell s d, dist y x ≤ r}

/-- **A lattice point is a centre of `nearCentres` if and only if each coordinate is within `s/2 + r` of that of
`x`.** -/
lemma mem_near_iff (hs : 0 ≤ s) (hr : 0 ≤ r) (x d : Tor p) :
    d ∈ nearCentres p s r x ↔ d ∈ Lat p s ∧ ∀ ν, ‖d ν - x ν‖ ≤ s / 2 + r := by
  constructor
  · rintro ⟨hd, y, hy, hyx⟩
    refine ⟨hd, fun ν => ?_⟩
    have h1 : ‖y ν - d ν‖ ≤ s / 2 := (coord_le (y - d) ν).trans (mem_cell.1 hy)
    have h2 : ‖y ν - x ν‖ ≤ r := (coord_le (y - x) ν).trans (by rw [← dist_eq_norm]; exact hyx)
    have := norm_sub_le (d ν - y ν) (x ν - y ν)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (d ν) (y ν), norm_sub_rev (x ν) (y ν)] at this
    linarith
  · rintro ⟨hd, h⟩
    choose y hy1 hy2 using fun ν => exists_between hs hr (d := d ν) (x := x ν) (by rw [norm_sub_rev]; exact h ν)
    refine ⟨hd, y, mem_cell.2 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun ν => hy1 ν), ?_⟩
    rw [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hr).2 fun ν => hy2 ν

/-- **At most `2⁴` centres.** -/
lemma near_card_le (hs : 0 < s) (hp : p = K * s) (hK : 0 < K) (hKe : Even K) (hr : 0 ≤ r) (hr4 : 4 * r ≤ s)
    (x : Tor p) (C : Finset (Tor p)) (hC : ∀ d ∈ C, d ∈ nearCentres p s r x) : C.card ≤ 16 := by
  set D : Fin 4 → Finset (AddCircle p) := fun ν => C.image fun d => d ν
  have hD : ∀ ν, (D ν).card ≤ 2 := fun ν => coord_card_le_two hs hp hK hKe hr hr4 (x ν) (D ν) fun t ht => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hdL, hdx⟩ := (mem_near_iff hs.le hr x d).1 (hC d hd)
    exact ⟨hdL ν, hdx ν⟩
  have hsub : C ⊆ Fintype.piFinset D := fun d hd =>
    Fintype.mem_piFinset.2 fun ν => Finset.mem_image_of_mem _ hd
  calc C.card ≤ (Fintype.piFinset D).card := Finset.card_le_card hsub
    _ = ∏ ν, (D ν).card := Fintype.card_piFinset D
    _ ≤ ∏ _ν : Fin 4, 2 := Finset.prod_le_prod (fun ν _ => hD ν)
    _ = 16 := by simp

/-- The point which agrees with `d'` in the coordinates `< k` and with `d` in the others. -/
def mixPt (d d' : Tor p) (k : ℕ) : Tor p := fun ν => if (ν : ℕ) < k then d' ν else d ν

/-- **Two centres are joined by a chain of centres which share walls**, one coordinate being changed at a time. -/
lemma near_chain (hs : 0 < s) (hp : p = K * s) (hK : 0 < K) (hr : 0 ≤ r) (hr4 : 4 * r ≤ s) (x : Tor p)
    {d d' : Tor p} (hd : d ∈ nearCentres p s r x) (hd' : d' ∈ nearCentres p s r x) :
    Relation.ReflTransGen (fun a b => a ∈ nearCentres p s r x ∧ b ∈ nearCentres p s r x ∧
      ∃ μ : Fin 4, b = a + Pi.single μ ((s : ℝ) : AddCircle p) ∨ a = b + Pi.single μ ((s : ℝ) : AddCircle p)) d d' := by
  obtain ⟨hdL, hdx⟩ := (mem_near_iff hs.le hr x d).1 hd
  obtain ⟨hdL', hdx'⟩ := (mem_near_iff hs.le hr x d').1 hd'
  have hmix : ∀ k, mixPt d d' k ∈ nearCentres p s r x := fun k => by
    refine (mem_near_iff hs.le hr x _).2 ⟨fun ν => ?_, fun ν => ?_⟩ <;> unfold mixPt <;> split_ifs
    exacts [hdL' ν, hdL ν, hdx' ν, hdx ν]
  have hstep : ∀ k : ℕ, Relation.ReflTransGen (fun a b => a ∈ nearCentres p s r x ∧ b ∈ nearCentres p s r x ∧
      ∃ μ : Fin 4, b = a + Pi.single μ ((s : ℝ) : AddCircle p) ∨ a = b + Pi.single μ ((s : ℝ) : AddCircle p))
      d (mixPt d d' k) := by
    intro k
    induction k with
    | zero =>
      have e : mixPt d d' 0 = d := by funext ν; simp [mixPt]
      rw [e]
    | succ k ih =>
      by_cases hk : k < 4
      · set μ : Fin 4 := ⟨k, hk⟩
        obtain ⟨j, hj, hjt⟩ := near_sub_eq hs hp hK hr hr4 (hdL' μ) (hdL μ) (hdx' μ) (hdx μ)
        have hupd : mixPt d d' (k + 1) = mixPt d d' k + Pi.single μ (d' μ - d μ) := by
          funext ν
          simp only [mixPt, Pi.add_apply, Pi.single_apply]
          by_cases hν : ν = μ
          · subst hν; simp [μ]
          · have hν' : (ν : ℕ) ≠ k := fun h => hν (Fin.ext h)
            by_cases h1 : (ν : ℕ) < k
            · simp [h1, show (ν : ℕ) < k + 1 by omega, hν]
            · simp [h1, show ¬ (ν : ℕ) < k + 1 by omega, hν]
        rw [abs_le] at hj
        have hj3 : j = 0 ∨ j = 1 ∨ j = -1 := by omega
        rcases hj3 with rfl | rfl | rfl
        · have e : mixPt d d' (k + 1) = mixPt d d' k := by
            rw [hupd, hjt]; simp
          rw [e]; exact ih
        · refine ih.tail ⟨hmix k, hmix (k + 1), μ, Or.inl ?_⟩
          rw [hupd, hjt]; simp
        · refine ih.tail ⟨hmix k, hmix (k + 1), μ, Or.inr ?_⟩
          rw [hupd, hjt, add_assoc, ← Pi.single_add]; simp
      · have e : mixPt d d' (k + 1) = mixPt d d' k := by
          funext ν; simp only [mixPt]
          have : (ν : ℕ) < 4 := ν.2
          simp only [show (ν : ℕ) < k + 1 from by omega, show (ν : ℕ) < k from by omega, ↓reduceIte]
        rw [e]; exact ih
  have e4 : mixPt d d' 4 = d' := by funext ν; simp [mixPt, ν.2]
  rw [← e4]
  exact hstep 4

end Torus

/-! ### The sets `X_c` of the sequence -/

section Seq

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **`X_c`**: the union of the cubes of `π_{n+1}` which contain a point within `Ma_n` of the point `x = c₋`. -/
def Xc (n : ℕ) (x : Torus) : Set Torus :=
  cubesOf S (gridSide S (S.L ^ S.mM) (n + 1)) (nearCentres (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) (n + 1))
    (gridSide S (S.L ^ S.mM) n) x)

variable {S}

lemma side_succ (n : ℕ) : gridSide S (S.L ^ S.mM) (n + 1) = S.L * gridSide S (S.L ^ S.mM) n := by
  unfold gridSide sp; ring

lemma four_r_le (hL4 : 4 ≤ S.L) (n : ℕ) : 4 * gridSide S (S.L ^ S.mM) n ≤ gridSide S (S.L ^ S.mM) (n + 1) := by
  rw [side_succ]
  have h := gridSide_pos S S.mM n
  have hL : (4 : ℝ) ≤ S.L := by exact_mod_cast hL4
  exact mul_le_mul_of_nonneg_right hL h.le

/-- **The ball of the radius `Ma_n` about `x` lies in `X_c`.** -/
lemma Xc_ball (n : ℕ) (x z : Torus) (hz : dist z x ≤ gridSide S (S.L ^ S.mM) n) : z ∈ Xc S n x := by
  obtain ⟨d, hd, hzd⟩ := cells_cover (gridSide_pos S S.mM (n + 1)) z
  exact mem_iUnion₂.2 ⟨d, ⟨hd, z, hzd, hz⟩, hzd⟩

/-- `X_c` is a union of cubes of `π_{n+1}`. -/
lemma Xc_cubeUnion (n : ℕ) (x : Torus) : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) (Xc S n x) :=
  ⟨nearCentres (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) (n + 1)) (gridSide S (S.L ^ S.mM) n) x, fun _ h => h.1, rfl⟩

/-- **`X_c` is a polymer of `π_{n+1}`**: a domain of `𝐃_{n+1}` which is not empty. -/
lemma Xc_isLocDomain (hL4 : 4 ≤ S.L) {n : ℕ} (hn : n + 1 ≤ S.k) (x : Torus) : IsLocDomain S (n + 1) (Xc S n x) ∧ (Xc S n x).Nonempty := by
  have hs := gridSide_pos S S.mM (n + 1)
  have hr := (gridSide_pos S S.mM n).le
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n + 1) (by have := S.mM_le; omega)
  refine ⟨⟨nearCentres (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) (n + 1)) (gridSide S (S.L ^ S.mM) n) x,
    fun _ h => h.1, rfl, fun c hc c' hc' => ?_⟩, ⟨x, Xc_ball n x x (by rw [dist_self]; exact hr)⟩⟩
  have hK : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (n + 1))) := by have := S.Lpos; positivity
  have hch := near_chain hs (by exact_mod_cast hp) hK hr (four_r_le hL4 n) x hc hc'
  induction hch with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (ih hbc.1).tail ⟨hbc.1, hbc.2.1, hbc.2.2⟩

/-- **`X_c` has at most `2⁴` cubes**: the centres of its cubes are at most `16`. -/
lemma Xc_card (hL4 : 4 ≤ S.L) {n : ℕ} (hn : n + 1 ≤ S.k) (x : Torus) (C : Finset Torus)
    (hC : ∀ d ∈ C, d ∈ nearCentres (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) (n + 1)) (gridSide S (S.L ^ S.mM) n) x) :
    C.card ≤ 16 := by
  have hs := gridSide_pos S S.mM (n + 1)
  have hr := (gridSide_pos S S.mM n).le
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n + 1) (by have := S.mM_le; omega)
  have hK : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (n + 1))) := by have := S.Lpos; positivity
  exact near_card_le hs (by exact_mod_cast hp) hK ⟨_, two_mul _⟩ hr (four_r_le hL4 n) x C hC

/-- **The number of the cubes of a domain**: the indices of the cubes of the grid in a domain correspond to the
centres of its cubes. -/
lemma card_cubesIn_le {s p : ℝ} {N : ℕ} [NeZero N] (hs : 0 < s) (h : s * N = p) {X : Set (Tor p)} {C : Finset (Tor p)}
    (hCL : ∀ c ∈ C, c ∈ Lat p s) (hX : X = ⋃ c ∈ C, cell s c) : (DomainGrid.cubesIn h X).card ≤ C.card := by
  subst h
  refine Finset.card_le_card_of_injOn (fun k => centre s N k) (fun k hk => ?_) fun k _ k' _ e =>
    DomainGrid.centre_injective hs e
  have hk' := (DomainGrid.mem_cubesIn X k).1 hk
  rw [hX] at hk'
  exact DomainGrid.centre_mem_of_cube_subset hs (C := (C : Set (Tor (s * N)))) (fun c hc => hCL c hc)
    (fun z hz => by
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hk' hz)
      exact mem_iUnion₂.2 ⟨c, hc, hzc⟩)

/-- The linear size of a domain of a grid which is not empty is at most the number of its cubes less one. -/
lemma size_le_of_gdom {s p : ℝ} {N : ℕ} [NeZero N] (hs : 0 < s) (h : s * N = p) {X : Set (Tor p)}
    (hg : DomainGrid.GDom p s X) (hne : X.Nonempty) :
    size s N (DomainGrid.cubesIn h X) ≤ ((DomainGrid.cubesIn h X).card : ℝ) - 1 := by
  subst h
  exact size_le_card_sub_one hs (DomainGrid.gdom_connected hs hg hne)

/-- **`d_j(X) ≤ #(X) - 1`** for a domain of `𝐃_j` which is not empty, `#(X)` the number of the centres of its cubes. -/
lemma linearSize_le_card {j : ℕ} (hj : j ≤ S.k) {X : Set Torus} (hX : IsLocDomain S j X) (hne : X.Nonempty)
    {C : Finset Torus} (hCL : ∀ c ∈ C, c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j))
    (hXC : X = ⋃ c ∈ C, cell (gridSide S (S.L ^ S.mM) j) c) : linearSize S j X ≤ (C.card : ℝ) - 1 := by
  have hs := gridSide_pos S S.mM j
  rw [linearSize_eq_size S hj]
  have hcard := card_cubesIn_le hs (scale_period S hj) hCL hXC
  have hsize : size (gridSide S (S.L ^ S.mM) j) (scaleCells S j) (DomainGrid.cubesIn (scale_period S hj) X) ≤
      ((DomainGrid.cubesIn (scale_period S hj) X).card : ℝ) - 1 := by
    exact size_le_of_gdom hs (scale_period S hj) ((isLocDomain_iff_gdom S j X).1 hX) hne
  have hc : ((DomainGrid.cubesIn (scale_period S hj) X).card : ℝ) ≤ C.card := by exact_mod_cast hcard
  linarith

/-- **`d_{n+1}(X_c) ≤ 15`.** -/
lemma Xc_linearSize (hL4 : 4 ≤ S.L) {n : ℕ} (hn : n + 1 ≤ S.k) (x : Torus) :
    linearSize S (n + 1) (Xc S n x) ≤ 15 := by
  obtain ⟨hdom, hne⟩ := Xc_isLocDomain hL4 hn x
  have hfin := (lat_finite (M := 2 * S.L ^ (S.mT + S.k - (S.mM + (n + 1)))) (by have := S.Lpos; positivity)
    (ellT_eq_gridSide S (m := S.mM) (j := n + 1) (by have := S.mM_le; omega))).subset
    (fun d (hd : d ∈ nearCentres (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) (n + 1)) (gridSide S (S.L ^ S.mM) n) x) =>
      hd.1)
  have h := linearSize_le_card hn hdom hne (C := hfin.toFinset) (fun c hc => ((Set.Finite.mem_toFinset _).1 hc).1)
    (by
      unfold Xc cubesOf
      ext z
      simp only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop])
  have hc := Xc_card hL4 hn x hfin.toFinset fun d hd => (Set.Finite.mem_toFinset _).1 hd
  have hc' : (hfin.toFinset.card : ℝ) ≤ 16 := by exact_mod_cast hc
  linarith

end Seq

end PairTerms
end CoreLean
