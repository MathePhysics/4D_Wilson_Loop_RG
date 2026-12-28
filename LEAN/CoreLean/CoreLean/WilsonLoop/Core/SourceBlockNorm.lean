module

public import CoreLean.LAGridExtend
public import CoreLean.WalkTA5
public import CoreLean.WilsonLoop.Core.BlockGradAtGaugeField
public import CoreLean.WilsonLoop.Core.BlockSeminormKinds
public import CoreLean.WilsonLoop.Core.CurrentMoveForms
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.PairQuad
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The block norms of forms with bounded numbers

The size of a source in divergence form is given in two ways in the Core.  The spaces of pairs and
the lemmas on the chain use the five numbers of `eq:local-divergence-size`, formed at each site with
the unit of its layer (`SecondEntryForms.IsOfUnitSizeOn`).  The walk expansions use the block norms
`[𝔰]_y` of `def:divergence-kinds`(iv), formed on the enlarged blocks `Δ̃(y)` (upstream's `divKind`).
This file bounds the second by the first: `a_y³[𝔰]_y ≤ (5 + 2τ)L^{2+β}γ` for forms with the numbers
`γ` near the block, if the transports of the configuration between the sites of `Δ̃(y)` are bounded
by `τ`.

## Main statements

* `WalkFamilies.sq_mul_supSet_add_localHolder_le`: the supremum and the Hölder modulus on `Δ̃(y)` of
  a family of functions, from its bounds in the units of the sites.
* `SecondEntryForms.IsOfUnitSizeOn.pow_mul_divKind_blk_le`: the block norm of forms.

## Implementation notes

* The numbers compare two sites `x`, `x'` for `|x - x'|₁ ≤ a(x)` only, and the unit of a site of
  `Δ̃(y)` may be `a_y/L`.  For the other pairs of `Δ̃(y)` the modulus is bounded by the values, and
  this is where the bound of the transports is used.  No smallness of the configuration is needed.

## References

* Core `def:local-divergence-form`, `eq:local-divergence-size`, `def:divergence-kinds`(iv),
  `eq:local-holder-norm`, `eq:separation`, `prop:parameter-field`(viii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SmallFieldBlocks Transports WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The supremum and the modulus on an enlarged block -/

namespace WalkFamilies

variable {T : SeqDom}

/-- **The supremum and the Hölder modulus on an enlarged block, from bounds in the units of the
sites** (Core `eq:local-holder-norm`, `eq:separation`): if `a(x)²‖f(x)‖ ≤ γ` on `Δ̃(y)` and
`a(x)²‖Ad_{U(q)}f(x') - f(x)‖ ≤ γ(|x - x'|₁/a(x))^β` for `|x - x'|₁ ≤ a(x)`, and the transports
between sites of `Δ̃(y)` are bounded by `τ`, then
`a_y²(‖f‖_{∞,Δ̃(y)} + [f]_{β;y}) ≤ (2 + τ)L^{2+β}γ`. -/
theorem sq_mul_supSet_add_localHolder_le {ι : Type*} [Fintype ι]
    (hRM : T.L ≤ T.R * T.L ^ T.mM) {U : Config N (SequenceAverages.N0 T)} {β γ τ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) {f : ι → Site (SequenceAverages.N0 T) → Mat} {y : Bp T}
    (hf : ∀ i, ∀ x ∈ blockTilde y, vectorBlockSpacing T x ^ 2 * ‖f i x‖ ≤ γ)
    (hh : ∀ i, ∀ x ∈ blockTilde y, ∀ x' ∈ blockTilde y, ∀ q, IsShortest x x' q → x ≠ x' →
      Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc x →
        vectorBlockSpacing T x ^ 2 * ‖Ad (U.hol q) (f i x') - f i x‖ ≤
          γ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc x) ^ β)
    (hU : ∀ x ∈ blockTilde y, ∀ x' ∈ blockTilde y, ∀ q, IsShortest x x' q →
      ∀ Z : Mat, ‖Ad (U.hol q) Z‖ ≤ τ * ‖Z‖) :
    (a0 T * aB T y) ^ 2 * (supSet f (blockTilde y) + localHolder U β f y) ≤
      (2 + τ) * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ β * γ := by
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hLβ : 1 ≤ (T.L : ℝ) ^ β := Real.one_le_rpow hL hβ
  have ha : 0 < aB T y := aB_pos T y
  set v := a0 T * aB T y with hv
  have hv₀ : 0 < v := mul_pos (a0_pos T) ha
  have hunit {x} (hx : x ∈ blockTilde y) : v ≤ T.L * vectorBlockSpacing T x :=
    WilsonLoop.vectorBlockSpacing_le_mul hRM ((Blocks.dinf_comm _ _).trans_le (le_of_lt hx))
  have hscale {x} (hx : x ∈ blockTilde y) : aB T y ≤ T.L * (T.L : ℝ) ^ T.toDomSeq.sc x := by
    have := hunit hx
    rw [hv, vectorBlockSpacing, mul_left_comm] at this
    exact le_of_mul_le_mul_left this (a0_pos T)
  -- a bound in the unit of a site of the enlarged block is one in the unit of the block
  have key {x} (hx : x ∈ blockTilde y) {t c : ℝ} (ht : 0 ≤ t)
      (h : vectorBlockSpacing T x ^ 2 * t ≤ c) : t ≤ (T.L : ℝ) ^ 2 * c / v ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    calc v ^ 2 * t ≤ (T.L * vectorBlockSpacing T x) ^ 2 * t := by
          gcongr
          exact hunit hx
      _ = (T.L : ℝ) ^ 2 * (vectorBlockSpacing T x ^ 2 * t) := by ring
      _ ≤ _ := by gcongr
  set M := (T.L : ℝ) ^ 2 * γ / v ^ 2 with hM
  have hM₀ : 0 ≤ M := by positivity
  have hsup : supSet f (blockTilde y) ≤ M := supSet_le _ _ hM₀ fun x hx ↦
    (pi_norm_le_iff_of_nonneg hM₀).2 fun i ↦ key hx (norm_nonneg _) (hf i x hx)
  have hhol : localHolder U β f y ≤ (1 + τ) * M * (T.L : ℝ) ^ β := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, x, x', q, hx, hx', hne, hq, rfl⟩
    have hd : 0 < (Blocks.d1 x x' : ℝ) := by exact_mod_cast d1_pos hne
    set r := (Blocks.d1 x x' : ℝ) / aB T y with hr
    have hr₀ : 0 < r := div_pos hd ha
    suffices h : ‖Ad (U.hol q) (f i x') - f i x‖ ≤ (1 + τ) * M * (T.L * r) ^ β by
      rw [Real.rpow_neg hr₀.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr₀ _)]
      refine h.trans_eq ?_
      rw [Real.mul_rpow (by positivity) hr₀.le]
      ring
    have hs : (0 : ℝ) < (T.L : ℝ) ^ T.toDomSeq.sc x := by positivity
    by_cases hle : Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc x
    · refine (key hx (norm_nonneg _) (hh i x hx x' hx' q hq hne hle)).trans ?_
      have h₁ : (Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc x ≤ T.L * r := by
        rw [hr, ← mul_div_assoc, div_le_div_iff₀ hs ha]
        calc _ ≤ (Blocks.d1 x x' : ℝ) * (T.L * (T.L : ℝ) ^ T.toDomSeq.sc x) := by
              gcongr
              exact hscale hx
          _ = _ := by ring
      calc _ = M * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc x) ^ β := by
            rw [hM]
            ring
        _ ≤ M * (T.L * r) ^ β := by gcongr
        _ ≤ (1 + τ) * M * (T.L * r) ^ β := by
            gcongr
            exact le_mul_of_one_le_left hM₀ (by linarith)
    · have h₁ : 1 ≤ (T.L * r) ^ β := by
        refine Real.one_le_rpow ?_ hβ
        rw [hr, ← mul_div_assoc, one_le_div ha]
        refine (hscale hx).trans ?_
        gcongr
        exact_mod_cast (not_le.1 hle).le
      have h₂ := key hx' (norm_nonneg _) (hf i x' hx')
      have h₃ := key hx (norm_nonneg _) (hf i x hx)
      calc _ ≤ τ * M + M := (norm_sub_le _ _).trans
            (add_le_add ((hU x hx x' hx' q hq _).trans (by gcongr)) h₃)
        _ = (1 + τ) * M := by ring
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁
  have hvM : v ^ 2 * M = (T.L : ℝ) ^ 2 * γ := mul_div_cancel₀ _ (by positivity)
  calc _ ≤ v ^ 2 * (M * (T.L : ℝ) ^ β + (1 + τ) * M * (T.L : ℝ) ^ β) := by
        gcongr
        exact hsup.trans (le_mul_of_one_le_right hM₀ hLβ)
    _ = (2 + τ) * (v ^ 2 * M) * (T.L : ℝ) ^ β := by ring
    _ = _ := by rw [hvM]; ring

end WalkFamilies

/-! ### The block norm of forms -/

namespace WilsonLoop

open WalkFamilies

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {F : SecondEntryForms N S.size} {U : Config N S.size} {X : Finset (Site S.size)} {β γ τ : ℝ}

/-- A shortest path between transported sites is a transported one, with the same transport. -/
private theorem exists_isShortest_of_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n')
    (U : Config N n) {x x' : Site n} {q : List (Bond n')}
    (hq : IsShortest (x.cast h) (x'.cast h) q) :
    ∃ q', IsShortest x x' q' ∧ (U.cast h).hol q = U.hol q' := by
  subst h
  exact ⟨q, hq, rfl⟩

/-- The box of a pair of sites near `y` and of a cell of side two lies near `y`. -/
private theorem dinf_ofs_lt {n : ℕ} [NeZero n] {x x' y : Site n} {r : ℕ} (hx : Blocks.dinf x y < r)
    (hx' : Blocks.dinf x' y < r) {P : Set (Fin 4 → ℤ)} (hP : ∀ p ∈ P, ∀ ν, 0 ≤ p ν ∧ p ν ≤ 2)
    {z : Fin 4 → ℤ} (hz : z ∈ boxHull (P ∪ (displacement x x' +ᵥ P))) :
    Blocks.dinf (LatticePaths.ofs x z) y < 3 * r := by
  have hxx := Blocks.dinf_triangle x y x'
  rw [Blocks.dinf_comm y x'] at hxx
  have hz' (ν : Fin 4) : |z ν| ≤ ((2 * r : ℕ) : ℤ) := by
    have hδ : (displacement x x' ν).natAbs ≤ Blocks.dinf x x' := by
      rw [natAbs_displacement]
      exact Finset.le_sup (f := fun ν ↦ Blocks.cd (x ν - x' ν)) (mem_univ ν)
    have hb : ∀ p ∈ P ∪ (displacement x x' +ᵥ P),
        -(Blocks.dinf x x' : ℤ) ≤ p ν ∧ p ν ≤ Blocks.dinf x x' + 2 := by
      rintro _ (hp | ⟨p, hp, rfl⟩)
      · have := hP _ hp ν
        omega
      · have := hP _ hp ν
        simp only [vadd_eq_add, Pi.add_apply]
        omega
    obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz ν
    have := hb p hp
    have := hb p' hp'
    rw [abs_le]
    omega
  have h₁ : Blocks.dinf (LatticePaths.ofs x z) x ≤ 2 * r := GridMaps.dinf_ofs_self_le x hz'
  have := Blocks.dinf_triangle (LatticePaths.ofs x z) x y
  omega

/-- **The block norm of forms with the numbers `γ`** (Core `def:divergence-kinds`(iv),
`eq:local-divergence-size`): if the five numbers of `(K, ψ, p)` on `X`, formed at each site with the
unit of its layer, are at most `γ`, the sites within `3a_y` of `y` lie in `X`, and the transports
between the sites of `Δ̃(y)` are bounded by `τ`, then `a_y³[(K, ψ, p)]_y ≤ (5 + 2τ)L^{2+β}γ`. -/
theorem SecondEntryForms.IsOfUnitSizeOn.pow_mul_divKind_blk_le [NeZero N]
    (h : F.IsOfUnitSizeOn D U X β γ) (hRM : S.L ≤ R * S.L ^ e) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hτ : 0 ≤ τ) {y : Bp D.toSeqDom}
    (hX : ∀ z : Site S.size, Blocks.dinf (z.cast D.size_eq_N0) y.1 <
      3 * S.L ^ D.toSeqDom.toDomSeq.sc y.1 → z ∈ X)
    (hU : ∀ x ∈ blockTilde y, ∀ x' ∈ blockTilde y, ∀ q, IsShortest x x' q →
      ∀ Z : Mat, ‖Ad ((U.cast D.size_eq_N0).hol q) Z‖ ≤ τ * ‖Z‖) :
    (a0 D.toSeqDom * aB D.toSeqDom y) ^ 3 * (divKind (N := N) (S := D.toSeqDom) β).blk
        (U.cast D.size_eq_N0) ((F.cast D.size_eq_N0).K, (F.cast D.size_eq_N0).ψ,
          (F.cast D.size_eq_N0).p) y ≤
      (5 + 2 * τ) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ β * γ := by
  have hE := D.size_eq_N0
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hLβ : 1 ≤ (S.L : ℝ) ^ β := Real.one_le_rpow hL hβ
  have hr : 0 < S.L ^ D.toSeqDom.toDomSeq.sc y.1 := pow_pos S.L_pos _
  have hunit (x : Site S.size) : S.spacing (D.toDomSeq.sc x) =
      vectorBlockSpacing D.toSeqDom (x.cast hE) := D.spacingAt_eq_vectorBlockSpacing x
  have hnear {x : Site S.size} (hx : x.cast hE ∈ blockTilde y) {z : Site S.size}
      (hz : Blocks.dinf z x ≤ 2) : z ∈ X := hX z <| by
    have h₁ := Blocks.dinf_triangle (z.cast hE) (x.cast hE) y.1
    have h₂ : Blocks.dinf (x.cast hE) y.1 < S.L ^ D.toSeqDom.toDomSeq.sc y.1 := hx
    rw [Blocks.dinf_cast] at h₁
    omega
  have hplaq {x : Site S.size} (hx : x.cast hE ∈ blockTilde y) (μ ν : Fin 4) :
      plaqCorners x μ ν ⊆ X := by
    have h₁ (κ : Fin 4) := dinf_add_unit x κ
    have h₂ := dinf_add_unit (x + unit _ μ) ν
    have h₃ := Blocks.dinf_triangle (x + unit _ μ + unit _ ν) (x + unit _ μ) x
    exact plaqCorners_subset_iff.2 ⟨hnear hx (by simp), hnear hx ((h₁ μ).trans one_le_two),
      hnear hx ((h₁ ν).trans one_le_two), hnear hx (by have := h₁ μ; omega)⟩
  -- the two families `K` and `ψ`
  have key {ι : Type} [Fintype ι] (cell : ι → Set (Fin 4 → ℤ))
      (hcell : ∀ i, ∀ p ∈ cell i, ∀ ν, 0 ≤ p ν ∧ p ν ≤ 2) (f : ι → Form0 N S.size)
      (g : ι → Site (SequenceAverages.N0 D.toSeqDom) → Mat)
      (hg : ∀ i (x : Site S.size), g i (x.cast hE) = f i x)
      (hf : ∀ i (x : Site S.size), x.cast hE ∈ blockTilde y →
        S.spacing (D.toDomSeq.sc x) ^ 2 * ‖f i x‖ ≤ γ)
      (hh : ∀ x ∈ X, HolderBoundOn U X {x} (S.L ^ D.toDomSeq.sc x) cell f
        (γ / S.spacing (D.toDomSeq.sc x) ^ 2) β) :
      (a0 D.toSeqDom * aB D.toSeqDom y) ^ 2 * (supSet g (blockTilde y) +
        localHolder (U.cast hE) β g y) ≤ (2 + τ) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ β * γ := by
    refine sq_mul_supSet_add_localHolder_le (T := D.toSeqDom) hRM hβ hγ hτ (fun i x hx ↦ ?_)
      (fun i x hx x' hx' q hq hne hd ↦ ?_) hU
    · obtain ⟨x, rfl⟩ := Site.cast_surjective hE x
      rw [hg, ← hunit]
      exact hf i x hx
    · obtain ⟨x, rfl⟩ := Site.cast_surjective hE x
      obtain ⟨x', rfl⟩ := Site.cast_surjective hE x'
      obtain ⟨q', hq', hhol⟩ := exists_isShortest_of_cast hE U hq
      have hxX : x ∈ X := hnear hx (by simp)
      have hs := pow_pos (S.spacing_pos (D.toDomSeq.sc x)) 2
      rw [Blocks.d1_cast, D.sc_toSeqDom_cast] at hd ⊢
      rw [hg, hg, hhol, ← hunit, ← le_div_iff₀' hs, mul_div_right_comm]
      refine (hh x hxX i x x' q' (mem_singleton_self x) (hnear hx' (by simp)) hq'
        (d1_pos fun h ↦ hne (congrArg _ h)) hd fun z hz ↦ hX _ ?_).trans_eq ?_
      · have := dinf_ofs_lt (y := y.1.cast hE.symm) (r := S.L ^ D.toSeqDom.toDomSeq.sc y.1)
          (by rw [← Blocks.dinf_cast hE, Site.cast_cast_symm]; exact hx)
          (by rw [← Blocks.dinf_cast hE, Site.cast_cast_symm]; exact hx') (hcell i) hz
        rwa [← Blocks.dinf_cast hE, Site.cast_cast_symm] at this
      · push_cast
        rfl
  have hKψ := add_le_add
    (key (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2) (fun i p hp ν ↦ by
        have h₁ (κ : Fin 4) : 0 ≤ (Pi.single κ 1 : Fin 4 → ℤ) ν ∧
            (Pi.single κ 1 : Fin 4 → ℤ) ν ≤ 1 := by
          rw [Pi.single_apply]
          split_ifs <;> simp
        have h₂ := h₁ i.1
        have h₃ := h₁ i.2
        simp only [plaqCell, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          constructor <;> (try simp only [Pi.zero_apply, Pi.add_apply]) <;> omega)
      (fun i ↦ F.K i.1 i.2) (fun i ↦ (F.cast hE).K i.1 i.2)
      (fun i x ↦ F.cast_K_apply_cast hE i.1 i.2 x)
      (fun i x hx ↦ (h x (hnear hx (by simp))).K_le x (mem_singleton_self x) _ _
        (hplaq hx i.1 i.2)) fun x hx ↦ (h x hx).K_holder)
    (key (fun _ : Unit ↦ siteCell) (fun _ p hp ν ↦ by simp [Set.mem_singleton_iff.1 hp])
      (fun _ ↦ F.ψ) (fun _ ↦ (F.cast hE).ψ) (fun _ x ↦ F.cast_ψ_apply_cast hE x)
      (fun _ x hx ↦ (h x (hnear hx (by simp))).ψ_le x (mem_singleton_self x)
        (hnear hx (by simp))) fun x hx ↦ (h x hx).ψ_holder)
  -- the form `p`, on the block of `y`
  set v := a0 D.toSeqDom * aB D.toSeqDom y with hv
  have hv₀ : 0 < v := mul_pos (a0_pos _) (aB_pos _ y)
  have hp : v ^ 3 * supSet (F.cast hE).p (blockOf y) ≤ γ := by
    rw [← le_div_iff₀' (pow_pos hv₀ 3)]
    refine supSet_le _ _ (by positivity) fun x hx ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2
      fun μ ↦ ?_
    obtain ⟨x, rfl⟩ := Site.cast_surjective hE x
    have hx' := blockOf_sub_tilde y hx
    have hxv : S.spacing (D.toDomSeq.sc x) = v := by
      rw [hunit, vectorBlockSpacing, SFBounds.sc_of_mem_blk _ y.2 hx]
      rfl
    rw [F.cast_p_apply_cast, le_div_iff₀' (pow_pos hv₀ 3), ← hxv]
    refine (h x (hnear hx' (by simp))).p_le (μ, x) (mem_innerBondsIn.2 fun ν _ ↦
      ⟨hplaq hx' ν μ, ?_⟩) (mem_singleton_self x)
    have h₀ : Blocks.dinf (x - unit _ ν) x ≤ 1 := dinf_sub_unit x ν
    have h₁ := dinf_add_unit (x - unit _ ν) μ
    have h₂ := dinf_add_unit x μ
    have h₃ := Blocks.dinf_triangle (x - unit _ ν + unit _ μ) (x - unit _ ν) x
    refine plaqCorners_subset_iff.2 ⟨hnear hx' (h₀.trans one_le_two), hnear hx' ?_,
      hnear hx' (h₃.trans (add_le_add h₁ h₀)), hnear hx' ?_⟩ <;> rw [sub_add_cancel]
    exacts [by simp, h₂.trans one_le_two]
  rw [divKind_blk, ← hv]
  have h₅ : γ ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ β * γ :=
    le_mul_of_one_le_left hγ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hLβ)
  calc _ = v ^ 3 * supSet (F.cast hE).p (blockOf y) + (v ^ 2 * (supSet (fun i : Fin 4 × Fin 4 ↦
          (F.cast hE).K i.1 i.2) (blockTilde y) + localHolder (U.cast hE) β
            (fun i : Fin 4 × Fin 4 ↦ (F.cast hE).K i.1 i.2) y) + v ^ 2 * (supSet (fun _ : Unit ↦
              (F.cast hE).ψ) (blockTilde y) + localHolder (U.cast hE) β
                (fun _ : Unit ↦ (F.cast hE).ψ) y)) := by
        field_simp
        ring
    _ ≤ _ := by linarith

end WilsonLoop

end CoreLean
