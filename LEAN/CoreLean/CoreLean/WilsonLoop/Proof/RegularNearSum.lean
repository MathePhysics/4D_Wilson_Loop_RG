module

public import CoreLean.WilsonLoop.Proof.CellSmoothAllBlockSizes
public import CoreLean.WilsonLoop.Proof.RegularCellDomains

/-!
# Reading the near sum in the gauge of a cell

## Main statements

* `ParameterConstants.TubeSetting.Admits.le_half_size` verifies the reference length
  at every layer of the history.
* `exists_nearCellBound` applies `lem:cell-smooth` at `m = i - j` and reads the
  terms on the original pairs using the inclusion of the cell cube in `Λ_j`.

## References

Core `sec:regular-values`, “The near part”, `eq:theorem-two`, `eq:cell-smooth`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N L : ℕ} {G : GaugeGroup N}

/-- **The reference length** (Core `sec:regular-values`). An admitted torus has
`32 M a_i ≤ ℓ_𝕋/2` at every layer `i ≤ k`. -/
theorem ParameterConstants.TubeSetting.Admits.le_half_size {PC : ParameterConstants L}
    {S : PC.TubeSetting} (h : S.Admits) {i : ℕ} (hi : i ≤ S.k) :
    32 * (S.cubeSystem.M : ℝ) * L ^ i ≤ S.cubeSystem.size / 2 := by
  have hL : 32 ≤ L ^ 4 := le_trans (by norm_num : 32 ≤ 3 ^ 4)
    (Nat.pow_le_pow_left PC.three_le_L _)
  have hr : 1 ≤ S.cubeSystem.R i := Nat.one_le_pow _ _ PC.odd_L.pos
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  suffices 32 * S.cubeSystem.M * L ^ i * 2 ≤ S.cubeSystem.size by exact_mod_cast this
  refine le_trans ?_ (h.mul_pow_le_size hi)
  rw [show 32 * S.cubeSystem.M * L ^ i * 2 =
    2 * 32 * (S.cubeSystem.M * 1 * L ^ i) by ring]
  gcongr

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The near part in the gauge of the cell** (Core `sec:regular-values`).
One small `t` suffices for all the exponents. The extra factor `M⁴` of
`lem:cell-smooth` is absorbed in `B`, chosen after the block size. -/
theorem exists_nearCellBound (hsimple : G.IsSimple) (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) (K : DensityConstructionConstants)
    (hκ : polarisationKappa ≤ K.κ) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ B : ℝ → ℝ, (∀ β', 0 ≤ B β') ∧
      ∀ β' ∈ Set.Ioc 0 βd, ∀ {PC : ParameterConstants L} (S : PC.TubeSetting), S.Admits →
      S.cubeSystem.eM = eM → ∀ c : DensityConstants S.cubeSystem G,
      c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N S.cubeSystem G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ S.k)
        (E : RegularFamily N (S.cubeSystem.pi (j + 1) hj) (S.cubeSystem.cells (j + 1) hj)),
      E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((S.cubeSystem.pi (j + 1) hj).unionSites X)
        K.terms.ᾱ₀ K.terms.ᾱ₁ K.terms.ᾱ₀) K.terms.E₀ K.κ →
      c.IsCovariantFamily hj E →
      ∀ {β : ℝ}, c.IsRefCoeff K.refCoeff (S.cubeSystem.size / 2) hj E K.terms.E₀ β →
      ∀ {n : ℕ} (ℓ : Label S.cubeSystem n) (U : Config N S.cubeSystem.size),
      (∀ X ∈ Cubes.domains (S.cubeSystem.pi (j + 1) hj).num,
        (S.cubeSystem.pi (j + 1) hj).unionSites X ⊆ ℓ.Λ (j + 1) →
        PairOn.ofCurrent (S.cubeSystem.spacing 0) c.hG _ U ∈
          pairSpace Pp (j + 1) ((S.cubeSystem.pi (j + 1) hj).unionSites X)
            K.terms.ᾱ₀ K.terms.ᾱ₁ K.terms.ᾱ₀) →
      ∀ b : (S.cubeSystem.pi (j + 1) hj).Idx, j + 1 + 2 ≤ ℓ.cellLayer hj b →
      IsSmoothPair G (j + 1) βd ((L : ℝ) ^ (ℓ.cellLayer hj b - (j + 1)))⁻¹ t β'
        (PairOn.ofCurrent (S.cubeSystem.spacing 0) c.hG (ℓ.lowerCellCube hj b) U) →
      ∃ u : Site S.cubeSystem.size → G.carrier,
        (∀ X ∈ Cubes.domains (S.cubeSystem.pi (j + 1) hj).num,
          ∀ hX : (S.cubeSystem.pi (j + 1) hj).unionSites X ⊆ ℓ.lowerCellCube hj b,
          ∀ z ∈ (S.cubeSystem.cells (j + 1) hj).pointsIn
            ((S.cubeSystem.pi (j + 1) hj).unionSites X),
          E X (((PairOn.ofCurrent (S.cubeSystem.spacing 0) c.hG (ℓ.lowerCellCube hj b) U).gauge
            fun x ↦ u x).interiorPart.restrict hX) z =
            E X (PairOn.ofCurrent (S.cubeSystem.spacing 0) c.hG _ U) z) ∧
        ‖E.nearCellSum β b (ℓ.cellReach hj b)
          (PairOn.ofCurrent (S.cubeSystem.spacing 0) c.hG (ℓ.lowerCellCube hj b) U) u‖ ≤
          B β' * (S.cubeSystem.M : ℝ) ^ 4 * ((L : ℝ) ^ (ℓ.cellLayer hj b - (j + 1)))⁻¹ ^
            (4 + β') := by
  obtain ⟨cD, hcD, H⟩ := exists_norm_nearCellSum_le_all_mc hsimple hL hP₀ hd Br mc eM
    K.terms.ᾱ₀_pos K.terms.ᾱ₁_pos hκ K.refCoeff
  choose! D hD using H
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let t := min 1 (cD / (L : ℝ) ^ eM)
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨by unfold t; positivity, min_le_left _ _⟩
  have hE₀ := K.terms.E₀_pos
  refine ⟨t, ht, fun β' ↦ |D β'| * K.terms.E₀ * ((L : ℝ) ^ eM) ^ 4, fun _ ↦ by positivity, ?_⟩
  intro β' hβ PC S hs he c hc Pp hp j hj E hE hcov β href n ℓ U hU b hi hpair
  let m := ℓ.cellLayer hj b - (j + 1)
  have hm : 2 ≤ m := by unfold m; omega
  have hmk : j + 1 + m ≤ S.k := by
    rw [show j + 1 + m = ℓ.cellLayer hj b by unfold m; omega]
    exact (ℓ.topLayer_le _).trans ℓ.ord_le
  have hM : (S.cubeSystem.M : ℝ) = (L : ℝ) ^ eM := by
    rw [CubeSystem.M, Nat.cast_pow, he, ParameterConstants.TubeSetting.cubeSystem_L]
  have htM : (S.cubeSystem.M : ℝ) * t ≤ cD := by
    rw [hM, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hsub := Label.lowerCellCube_subset_Λ hi
  unfold Label.lowerCellCube Label.cellReach at hpair hsub ⊢
  rw [ite_eq_left hi] at hpair hsub ⊢
  obtain ⟨u, A, F, H⟩ := hpair
  obtain ⟨heval, hnorm⟩ := hD β' hβ S.cubeSystem rfl he c hc Pp hp hj E hE hcov
    (hs.le_half_size le_rfl) (half_le_self (by positivity)) href m hm (hs.le_half_size hmk) t ht htM
    b _ u A F H
  refine ⟨u, fun X hX hQ ↦ (heval X hX hQ).2 (hU X hX (hQ.trans hsub)), hnorm.trans ?_⟩
  rw [hM]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) hE₀.le) (by positivity)).trans_eq (by ring)

end CoreLean.WilsonLoop
