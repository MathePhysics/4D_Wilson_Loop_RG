module

public import CoreLean.WilsonLoop.Core.CurrentDataOscillation
public import CoreLean.WilsonLoop.Core.SupportFieldCast
public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.WilsonLoop.Core.TwoRunAverages

/-!
# Local Hölder bounds at the translates of a pair of coarse sites

A pair of sites `y, y'` of `T^{(j+1)}` is the pair `Ly, Ly'` of `T^{(j)}`, and its translate by a
vector `v` is the pair `Ly + v, Ly' + v`, at `L` times the distance.  The Hölder bounds of the
library are local (`HolderBoundOn`): a pair counts only if the box of its two cells lies in the
domain.  This file shows that the box of the translated pair stays near the box of the pair `y, y'`,
so that a local Hölder bound on `T^{(j)}` bounds the differences at the translated pairs with the
same constant.  This is the step "its Hölder quotient at a pair of sites is at most that of `∇𝐀` at
the translated pairs, which lie in `S⁺` and have the same distance" of Supplement
`S-lem:two-lattice-current`(ii).

## Main statements

* `CoreLean.MultiscaleAverages.exists_near_of_mem_boxHull_of_le`: a point of the box of two cells
  at the displacement `Lδ` is within `h + w` of `Lq`, for some `q` between `0` and `δ`; `L = 2h + 1`
  and `w` is the extent of the cells.
* `CoreLean.MultiscaleAverages.exists_ofs_up_add_eq`: the same on the torus, for the box of a
  translated pair.
* `CoreLean.MultiscaleAverages.ofs_up_add_mem_siteNbhd`: **the translated box inclusion**, for the
  neighbourhoods of a set of coarse sites.
* `CoreLean.WilsonLoop.HolderBoundOn.norm_Ad_hol_finePath_shift_sub_le`: the Hölder bound at a
  translated pair, at any configuration, with the transports along the translated path.
* `CoreLean.WilsonLoop.HolderBoundOn.translate_up`: at the trivial configuration, the translate
  `y ↦ f(Ly + v)` has the Hölder bound of `f`, on the coarse lattice.
* `CoreLean.WilsonLoop.HolderBoundOn.translate_firstBlock`: the case of
  `S-lem:two-lattice-current`(ii), read on the lattice of run A.

## Implementation notes

* The error `h + w` is half a block plus a cell.  For plaquettes (`w = 2`) and `|v|_∞ ≤ 5h` the
  translated box lies within `3L + 5h + h + 2 ≤ 6L` of `S`, which is the radius of `S⁺`; an error
  of a whole block would not fit.
* The transports along the translated path at a nontrivial field are not those of the averaged field
  along the coarse path; `translate_up` is therefore stated at the trivial configuration, as in the
  source.

## References

* Supplement `S-lem:two-lattice-current`, `S-def:regular-families`, `S-lem:regular-averages`.
* Core `def:local-divergence-form`, `eq:holder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace MultiscaleAverages

open LatticePaths Transports Blocks WilsonLoop

variable {h m k j : ℕ}

local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)

/-! ### The box of a translated pair -/

/-- The `ℓ^∞`-distance of two sites of `T^{(j+1)}` in the units of `T^{(j)}`. -/
theorem dinf_up_add (hj : j < k) (y y' : Site Coarse) (w : Site Fine) :
    dinf (up h m k j y + w) (up h m k j y' + w) = (2 * h + 1) * dinf y y' := by
  simp only [dinf, ← natAbs_displacement, displacement_up_add hj, Int.natAbs_mul,
    Int.natAbs_natCast]
  exact (Finset.apply_sup_eq_sup_comp (fun d ↦ (2 * h + 1) * d)
    (fun a b ↦ Nat.mul_max_mul_left _ a b |>.symm) (mul_zero _)).symm

/-- **Rounding to a multiple of `L = 2h + 1`**: an integer between `La` and `Lb + w` is within
`h + w` of `Lq` for some `q` between `a` and `b`. -/
theorem exists_natAbs_sub_mul_le {a b t : ℤ} {w : ℕ} (hab : a ≤ b)
    (ha : ((2 * h + 1 : ℕ) : ℤ) * a ≤ t) (hb : t ≤ ((2 * h + 1 : ℕ) : ℤ) * b + w) :
    ∃ q, a ≤ q ∧ q ≤ b ∧ (t - ((2 * h + 1 : ℕ) : ℤ) * q).natAbs ≤ h + w := by
  set L : ℤ := ((2 * h + 1 : ℕ) : ℤ) with hL
  have hL₀ : 0 < L := by omega
  have hLab : L * a ≤ L * b := mul_le_mul_of_nonneg_left hab hL₀.le
  -- `c` is `t` clipped to `[La, Lb]`, and `q` the integer nearest to `c / L`.
  set c : ℤ := min t (L * b) with hc
  have hd := Int.emod_add_mul_ediv (c + h) L
  have hm₀ := Int.emod_nonneg (c + h) hL₀.ne'
  have hm₁ := Int.emod_lt_of_pos (c + h) hL₀
  refine ⟨(c + h) / L, ?_, ?_, by omega⟩
  · rw [Int.le_ediv_iff_mul_le hL₀, mul_comm]
    omega
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hL₀, add_mul, mul_comm b]
    omega

/-- **A point of the box of two cells at the displacement `Lδ` is near the box of `0` and `δ`**
(Supplement, the proofs of `S-lem:regular-averages`(i) and `S-lem:two-lattice-current`(ii)): for
cells of extent `w`, it is within `h + w` of `Lq` for some `q` between `0` and `δ`. -/
theorem exists_near_of_mem_boxHull_of_le {C : Set (Fin 4 → ℤ)} {w : ℕ}
    (hC : ∀ v ∈ C, ∀ σ, 0 ≤ v σ ∧ v σ ≤ w) {δ z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (C ∪ ((fun ν ↦ ((2 * h + 1 : ℕ) : ℤ) * δ ν) +ᵥ C))) :
    ∃ q ∈ Set.uIcc 0 δ, ∀ ν, (z ν - ((2 * h + 1 : ℕ) : ℤ) * q ν).natAbs ≤ h + w := by
  have hL : (0 : ℤ) ≤ ((2 * h + 1 : ℕ) : ℤ) := by positivity
  have key (ν) : ∀ p ∈ C ∪ ((fun ν ↦ ((2 * h + 1 : ℕ) : ℤ) * δ ν) +ᵥ C),
      ((2 * h + 1 : ℕ) : ℤ) * min 0 (δ ν) ≤ p ν ∧
        p ν ≤ ((2 * h + 1 : ℕ) : ℤ) * max 0 (δ ν) + w := by
    rw [mul_min_of_nonneg _ _ hL, mul_max_of_nonneg _ _ hL, mul_zero]
    rintro p (hp | ⟨p, hp, rfl⟩)
    · have := hC p hp ν
      omega
    · have := hC p hp ν
      simp only [vadd_eq_add, Pi.add_apply]
      omega
  have hq (ν) : ∃ q, min 0 (δ ν) ≤ q ∧ q ≤ max 0 (δ ν) ∧
      (z ν - ((2 * h + 1 : ℕ) : ℤ) * q).natAbs ≤ h + w := by
    obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz ν
    exact exists_natAbs_sub_mul_le min_le_max ((key ν p hp).1.trans h₁)
      (h₂.trans (key ν p' hp').2)
  choose q hq₁ hq₂ hq₃ using hq
  exact ⟨q, ⟨fun ν ↦ by simpa using hq₁ ν, fun ν ↦ by simpa using hq₂ ν⟩, hq₃⟩

/-- If the box of two cells of base sites `y` and `y'` lies in `X`, so does the box of `y, y'`. -/
theorem ofs_mem_of_mem_uIcc {n : ℕ} {X : Finset (Site n)} {C : Set (Fin 4 → ℤ)} (hC₀ : 0 ∈ C)
    {y y' : Site n} (hX : ∀ z ∈ boxHull (C ∪ (displacement y y' +ᵥ C)), ofs y z ∈ X) :
    ∀ z ∈ Set.uIcc 0 (displacement y y'), ofs y z ∈ X := fun z hz ↦ by
  refine hX z (boxHull_mono (P := {0, displacement y y'}) ?_ (by rwa [boxHull_pair]))
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Or.inl hC₀, Or.inr ⟨0, hC₀, by simp⟩⟩

/-- **The box of a translated pair on the torus**: if the box of the cells of `y, y'` lies in `X`,
then every point of the box of the cells of `Ly + v, Ly' + v` is `Lp + v + t` for a site `p` of `X`
and an offset `t` of at most `h + w`, `w` the extent of the cells. -/
theorem exists_ofs_up_add_eq (hj : j < k) {X : Finset (Site Coarse)} {C : Set (Fin 4 → ℤ)} {w : ℕ}
    (hC₀ : 0 ∈ C) (hC : ∀ v ∈ C, ∀ σ, 0 ≤ v σ ∧ v σ ≤ w) {y y' : Site Coarse}
    (hX : ∀ z ∈ boxHull (C ∪ (displacement y y' +ᵥ C)), ofs y z ∈ X) (v : Site Fine)
    {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (C ∪ (displacement (up h m k j y + v) (up h m k j y' + v) +ᵥ C))) :
    ∃ p ∈ X, ∃ t : Fin 4 → ℤ, (∀ σ, (t σ).natAbs ≤ h + w) ∧
      ofs (up h m k j y + v) z = ofs (up h m k j p + v) t := by
  rw [displacement_up_add hj] at hz
  obtain ⟨q, hq, hzq⟩ := exists_near_of_mem_boxHull_of_le hC hz
  refine ⟨ofs y q, ofs_mem_of_mem_uIcc hC₀ hX q hq,
    fun ν ↦ z ν - ((2 * h + 1 : ℕ) : ℤ) * q ν, hzq, ?_⟩
  rw [LevelsBridge.up_ofs h m k j hj]
  funext ν
  simp only [ofs, AxialStraightLattice.Lz, Pi.add_apply]
  push_cast
  ring

/-- **The translated box inclusion** (Supplement, the proof of `S-lem:two-lattice-current`(ii)): if
the box of the cells of `y, y'` lies within the distance `r` of `S`, then the box of the cells of
`Ly + v, Ly' + v` lies within the distance `Lr + |v|_∞ + h + w` of the sites `Ls`, `s ∈ S`. -/
theorem ofs_up_add_mem_siteNbhd (hj : j < k) {S : Finset (Site Coarse)} {C : Set (Fin 4 → ℤ)}
    {w r ρ R : ℕ} (hC₀ : 0 ∈ C) (hC : ∀ v ∈ C, ∀ σ, 0 ≤ v σ ∧ v σ ≤ w) {y y' : Site Coarse}
    (hX : ∀ z ∈ boxHull (C ∪ (displacement y y' +ᵥ C)), ofs y z ∈ siteNbhd S r) {v : Site Fine}
    (hv : dinf v 0 ≤ ρ) (hR : (2 * h + 1) * r + ρ + h + w ≤ R) {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (C ∪ (displacement (up h m k j y + v) (up h m k j y' + v) +ᵥ C))) :
    ofs (up h m k j y + v) z ∈ siteNbhd (S.image (up h m k j)) R := by
  obtain ⟨p, hp, t, ht, e⟩ := exists_ofs_up_add_eq hj hC₀ hC hX v hz
  obtain ⟨s, hs, hps⟩ := mem_siteNbhd.1 hp
  refine mem_siteNbhd.2 ⟨up h m k j s, Finset.mem_image_of_mem _ hs, ?_⟩
  rw [e]
  have h₁ : dinf (ofs (up h m k j p + v) t) (up h m k j p + v) ≤ h + w :=
    dinf_le_iff.2 fun σ ↦ by
      simpa [ofs] using (cd_intCast_le (N := Fine) (t σ)).trans (ht σ)
  have h₂ : dinf (up h m k j p + v) (up h m k j p) ≤ ρ := by
    simpa using (dinf_add_left v 0 (up h m k j p)).trans_le hv
  have h₃ : dinf (up h m k j p) (up h m k j s) ≤ (2 * h + 1) * r :=
    (by simpa using dinf_up_add hj p s 0 : _ = _).trans_le (Nat.mul_le_mul_left _ hps)
  have h₄ := dinf_triangle (ofs (up h m k j p + v) t) (up h m k j p + v) (up h m k j s)
  have h₅ := dinf_triangle (up h m k j p + v) (up h m k j p) (up h m k j s)
  omega

end MultiscaleAverages

namespace WilsonLoop

open LatticePaths Transports Blocks MultiscaleAverages

/-! ### Transport along an equality of the sizes -/

section Cast

variable {n n' : ℕ}

/-- The neighbourhood of the transported set is the transported neighbourhood. -/
theorem siteNbhd_map_castEquiv [NeZero n] [NeZero n'] (e : n = n') (S : Finset (Site n)) (ρ : ℕ) :
    siteNbhd (S.map (Site.castEquiv e).toEmbedding) ρ =
      (siteNbhd S ρ).map (Site.castEquiv e).toEmbedding := by
  subst e
  ext x
  simp

/-- **The Hölder bound along an equality of the sizes**: the transported components have the bound
of the components, on the transported sets and at the transported configuration. -/
theorem HolderBoundOn.cast (e : n = n') {U : Config N n} {X T : Finset (Site n)} {s : ℕ}
    {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β : ℝ}
    (hf : HolderBoundOn U X T s cell f c β) :
    HolderBoundOn (U.cast e) (X.map (Site.castEquiv e).toEmbedding)
      (T.map (Site.castEquiv e).toEmbedding) s cell (fun i y ↦ f i (y.cast e.symm)) c β := by
  subst e
  simpa using hf

end Cast

/-! ### The Hölder bound at a translated pair -/

section Translate

variable {h m k j s : ℕ} {ι : Type*} {C : ι → Set (Fin 4 → ℤ)} {c β : ℝ}

/-- **The Hölder bound at a translated pair** (Supplement, the proofs of
`S-lem:regular-averages`(i) and `S-lem:two-lattice-current`(ii)): a Hölder bound on `Y` at the scale
`L s` bounds the difference of the values at `Ly' + v` and `Ly + v`, with the transport along the
translate of the path `[γ]`, by the Hölder weight of the pair `y, y'` at the scale `s`, if the box
of the translated pair lies in `Y`. -/
theorem HolderBoundOn.norm_Ad_hol_finePath_shift_sub_le {U : Config N (nn h m k j)}
    {Y : Finset (Site (nn h m k j))} {f : ι → Form0 N (nn h m k j)}
    (hf : HolderBoundOn U Y Y ((2 * h + 1) * s) C f c β) (hj : j < k) {i : ι} (hC₀ : 0 ∈ C i)
    {y y' : Site (nn h m k (j + 1))} {γ : List (Bond (nn h m k (j + 1)))} (hγ : IsShortest y y' γ)
    (hd₀ : 0 < d1 y y') (hds : d1 y y' ≤ s) {v : Site (nn h m k j)}
    (hY : ∀ z ∈ boxHull (C i ∪ (displacement (up h m k j y + v) (up h m k j y' + v) +ᵥ C i)),
      ofs (up h m k j y + v) z ∈ Y) :
    ‖Ad (U.hol ((finePath γ).map (Bond.shift · v))) (f i (up h m k j y' + v)) -
        f i (up h m k j y + v)‖ ≤ c * ((d1 y y' : ℝ) / s) ^ β := by
  have hbox := ofs_mem_of_mem_uIcc hC₀ hY
  have hdist := d1_up_add hj y y' v
  have := hf i _ _ _ (by simpa [ofs_zero] using hbox _ Set.left_mem_uIcc)
    (by simpa using hbox _ Set.right_mem_uIcc) (isShortest_finePath_shift hj hγ v)
    (by rw [hdist]; positivity) (by rw [hdist]; exact Nat.mul_le_mul_left _ hds) hY
  rw [hdist] at this
  refine this.trans_eq ?_
  push_cast
  rw [mul_div_mul_left _ _ (by positivity)]

/-- **The Hölder bound of a translate at the trivial configuration** (Supplement
`S-lem:two-lattice-current`(ii)): if `f` has the Hölder bound `c` at the scale `L s` on the sites
within the distance `R` of the sites `Ly`, `y ∈ S`, then `y ↦ f(Ly + v)` has the bound `c` at the
scale `s` on the coarse sites within the distance `r` of `S`, for `Lr + |v|_∞ + h + w ≤ R` and cells
of extent `w`. -/
theorem HolderBoundOn.translate_up (hj : j < k) {S : Finset (Site (nn h m k (j + 1)))}
    {w r ρ R : ℕ} (hC₀ : ∀ i, 0 ∈ C i) (hC : ∀ i, ∀ o ∈ C i, ∀ σ, 0 ≤ o σ ∧ o σ ≤ w)
    {f : ι → Form0 N (nn h m k j)} {v : Site (nn h m k j)} (hv : dinf v 0 ≤ ρ)
    (hR : (2 * h + 1) * r + ρ + h + w ≤ R)
    (hf : HolderBoundOn 1 (siteNbhd (S.image (up h m k j)) R) (siteNbhd (S.image (up h m k j)) R)
      ((2 * h + 1) * s) C f c β) :
    HolderBoundOn 1 (siteNbhd S r) (siteNbhd S r) s C (fun i y ↦ f i (up h m k j y + v)) c β :=
  fun i y y' γ _ _ hγ hd₀ hds hX ↦ by
    simpa only [Config.hol_one] using hf.norm_Ad_hol_finePath_shift_sub_le hj (hC₀ i) hγ hd₀ hds
      fun _ hz ↦ ofs_up_add_mem_siteNbhd hj (hC₀ i) (hC i) hX hv hR hz

/-- **The Hölder tests of the translated fine plaquettes** (Supplement
`S-lem:two-lattice-current`(ii), "the translated pairs, which lie in `S⁺` and have the same
distance"): let `f` be a family of components of the plaquettes of `T^{(-1)}` with the Hölder bound
`c` at the scale `L s` formed on the sites within the distance `6a₀` of `S`.  Then for every vector
`v` with `|v|_∞ ≤ 5h`, such as the difference of a point of a line of the average and its first
site `Ly`, the translate `y ↦ f(Ly + v)` has the bound `c` at the scale `s` formed on the sites of
the lattice of run A within the distance `3a₀` of `S`.

The two sets are `liftNbhd S (6 * (2 * h + 1))` and `runANbhd S 3` of
`CoreLean.WilsonLoop.Core.TwoLatticeCurrent`, written out. -/
theorem HolderBoundOn.translate_firstBlock {S : Finset (Site (nn h m (k + 1) 1))}
    {f : Fin 4 × Fin 4 → Form0 N (nn h m (k + 1) 0)} {v : Site (nn h m (k + 1) 0)}
    (hv : dinf v 0 ≤ 5 * h)
    (hf : HolderBoundOn 1 (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)))
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) ((2 * h + 1) * s)
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2) f c β) :
    HolderBoundOn 1 (siteNbhd (S.map (Site.castEquiv (nn_succ_succ h m k 0)).toEmbedding) 3)
      (siteNbhd (S.map (Site.castEquiv (nn_succ_succ h m k 0)).toEmbedding) 3) s
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (fun q y ↦ f q (up h m (k + 1) 0 (y.cast (nn_succ_succ h m k 0).symm) + v)) c β := by
  have hcoarse : HolderBoundOn 1 (siteNbhd S 3) (siteNbhd S 3) s
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (fun q y ↦ f q (up h m (k + 1) 0 y + v)) c β :=
    HolderBoundOn.translate_up (j := 0) (w := 2) k.succ_pos
      (fun q : Fin 4 × Fin 4 ↦ zero_mem_plaqCell q.1 q.2)
      (fun _ _ ho σ ↦ mem_Icc_of_mem_plaqCell ho σ) hv (by omega) hf
  have := hcoarse.cast (nn_succ_succ h m k 0)
  rwa [Config.cast_one, ← siteNbhd_map_castEquiv] at this

end Translate

end WilsonLoop

end CoreLean
