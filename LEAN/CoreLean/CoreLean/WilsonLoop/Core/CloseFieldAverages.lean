module

public import CoreLean.RetainedDataExtension
public import CoreLean.WilsonLoop.Core.BlockAverageNearOne
public import CoreLean.WilsonLoop.Core.CentralBondAverage
public import CoreLean.WilsonLoop.Core.StepCascade
public import CoreLean.WilsonLoop.Core.StepMoveFieldLocality
public import CoreLean.WilsonLoop.Lattice.BondEnds

/-!
# The averages of close fields, and the central bond

Two gauge fields whose values on the bonds of the two blocks of a bond `c` of the coarse lattice
are within `δ` of each other have averages at `c` within `C δ`, when the loops of `c` are small
(Core `prop:relative-average-order`(vi) for one step; `eq:average`).  With `lem:central-bond` this
gives the form of `eq:old-tests-central` in the proof of Core `lem:old-tests`(i): if two fields `V`,
`R` have *the same* average at `c` and are within `δ` of each other on the bonds of the two blocks
other than the central bond `b_0`, then they are within `C δ` of each other on `b_0` too.

## Main statements

* `CoreLean.WilsonLoop.norm_blockAverage_mul_inv_sub_one_le_of_avgLoopsAt`: the averages of two
  fields whose loops and whose bonds are near each other.
* `CoreLean.WilsonLoop.exists_norm_blockAverage_mul_inv_sub_one_le`: the averages of two close
  fields.
* `CoreLean.WilsonLoop.exists_norm_unitCentralBond_sub_one_le_of_blockAverage_eq`: the central bond
  of two close fields with the same average.
* `CoreLean.WilsonLoop.exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq`: the same for two
  fields of `T^{(n)}` and a bond of `T^{(n+1)}` (`Scales.centralBondAt`), of which one has small
  plaquettes in the two blocks.
* `CoreLean.WilsonLoop.exists_apply_centralBondAt_eq_of_stepAverage_eq`: two fields of `T^{(n)}`
  with the same average at `c` which agree at the other bonds of the two blocks agree at `b_0`.
* `CoreLean.WilsonLoop.Scales.centralBondAt_mem_bondsWithin_bondCells_iff`: the central bond of `c`
  is the only central bond with both ends in the two blocks of `c`.

## Implementation notes

* The hypothesis on the reference field is on its loops (`Config.AvgLoopsAt`), not on its plaquettes
  as in `prop:relative-average-order`: with small loops the logarithm in `eq:average-exponent` is
  Lipschitz, and no gauge is needed.  Small plaquettes in the two blocks give small loops, with the
  factor `4 √N L²` (`Scales.avgLoopsAt_of_plaqDev_le`).  The constants depend on `L`, `G` and `r_G`
  only.
* `prop:relative-average-order`(vi) for the averages of all orders is
  `exists_bondDeviation_fieldAverage_move_move_le` (`Core/MovedAverageDeviation.lean`): there the
  second field is a moved field `e^{iA} e^{iA'} U`, given with its form `A`, which is small at every
  bond of the blocks.  Here the average is of order one and two fields are given, without a form of
  which one is a move, as the two fields of `eq:old-tests-central` are.
* Upstream's `RetainedDataExtension.dataExtension_avgM_reference_stability` is the comparison with
  one reference field, the straight one (`AxialReference.V0`), all of whose loops are `1`.
* Both fields have values in `G`.  The complex case of `prop:relative-average-order` is not treated
  here.

## References

* Core (`BALABAN_CORE.tex`), `def:average`, `prop:relative-average-order`(vi), `lem:central-bond`,
  `lem:old-tests` (`eq:old-tests-central`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa

namespace Average

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- **The averages of two close families of transports** (`eq:average`): if the loops of both
families are in `G` and in the ball of radius `r_G`, on which the logarithm has the Lipschitz
constant `K`, corresponding loops are within `δ` of each other, and the straight transports have
`‖k k₂⁻¹ - 1‖ ≤ δ'`, then the averages have `‖M M₂⁻¹ - 1‖ ≤ K δ + δ'`. -/
theorem norm_avg_mul_inv_sub_one_le {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ}
    (hr : G.IsLogRadius r) {K : NNReal}
    (hK : LipschitzOnWith K (LogM (N := N)) (Metric.closedBall 1 r))
    {g g₂ : ∀ x, P x → GLN} {h h₂ : ι → GLN} {g' g₂' : ∀ x, P' x → GLN} {k k₂ : GLN}
    (hl : ∀ x Γ Γ', loop g h g' k x Γ Γ' ∈ G.carrier)
    (hl₂ : ∀ x Γ Γ', loop g₂ h₂ g₂' k₂ x Γ Γ' ∈ G.carrier)
    (hb : ∀ x Γ Γ', InBall r (loop g h g' k x Γ Γ'))
    (hb₂ : ∀ x Γ Γ', InBall r (loop g₂ h₂ g₂' k₂ x Γ Γ')) {δ δ' : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x Γ Γ', ‖(loop g h g' k x Γ Γ' : Mat) - loop g₂ h₂ g₂' k₂ x Γ Γ'‖ ≤ δ)
    (hk : ‖((k * k₂⁻¹ : GLN) : Mat) - 1‖ ≤ δ') :
    ‖((avg (InBall r) logU g h g' k * (avg (InBall r) logU g₂ h₂ g₂' k₂)⁻¹ : GLN) : Mat) - 1‖ ≤
      K * δ + δ' := by
  have hβ : IsSelfAdjoint (beta logU g h g' k) :=
    (GaugeGroup.beta_logU_mem_lie hG hr g h g' k hl hb).1
  have hβ₂ : IsSelfAdjoint (beta logU g₂ h₂ g₂' k₂) :=
    (GaugeGroup.beta_logU_mem_lie hG hr g₂ h₂ g₂' k₂ hl₂ hb₂).1
  -- the exponents
  have hsub : ‖beta logU g h g' k - beta logU g₂ h₂ g₂' k₂‖ ≤ K * δ := by
    have e : beta logU g h g' k - beta logU g₂ h₂ g₂' k₂ = ∑ x, ∑ Γ, ∑ Γ', wt P P' x •
        ((1 / Complex.I : ℂ) •
          (logU (loop g h g' k x Γ Γ') - logU (loop g₂ h₂ g₂' k₂ x Γ Γ'))) := by
      simp only [beta, smul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine norm_wsum_le _ (by positivity) fun x Γ Γ' ↦ ?_
    rw [norm_smul, one_div, norm_inv, Complex.norm_I, inv_one, one_mul]
    refine (hK.norm_sub_le (mem_closedBall_iff_norm.2 (hb x Γ Γ'))
      (mem_closedBall_iff_norm.2 (hb₂ x Γ Γ'))).trans ?_
    gcongr
    exact hd x Γ Γ'
  have hE := isU_expU_I_smul hβ
  have hE₂ := isU_expU_I_smul hβ₂
  -- `M M₂⁻¹ = e^{iβ} (k k₂⁻¹) e^{-iβ₂}`
  set E := expU (Complex.I • beta logU g h g' k)
  set E₂ := expU (Complex.I • beta logU g₂ h₂ g₂' k₂)
  have e : avg (InBall r) logU g h g' k * (avg (InBall r) logU g₂ h₂ g₂' k₂)⁻¹ =
      E * (k * k₂⁻¹) * E₂⁻¹ := by
    rw [avg, avg, ite_eq_left hb, ite_eq_left hb₂]
    change E * k * (E₂ * k₂)⁻¹ = _
    group
  rw [e, norm_mul_inv_sub_one'' hE₂]
  calc ‖((E * (k * k₂⁻¹) : GLN) : Mat) - E₂‖
      = ‖(E : Mat) * (((k * k₂⁻¹ : GLN) : Mat) - 1) + ((E : Mat) - E₂)‖ := by
        rw [Units.val_mul]; congr 1; noncomm_ring
    _ ≤ ‖((k * k₂⁻¹ : GLN) : Mat) - 1‖ + ‖(E : Mat) - E₂‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [CStarRing.norm_mem_unitary_mul _ hE]
    _ ≤ δ' + K * δ := add_le_add hk ((norm_expU_sub_expU_le hβ hβ₂).trans hsub)
    _ = _ := add_comm _ _

end Average

namespace WilsonLoop

open BlockPaths AverageHolo CoreLean.Average CubeGrid

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

omit [CompactSpace G.carrier] in
/-- The transports of two fields along a path in the two blocks of a bond, which are within `δ` of
each other on the bonds of these blocks, are within `|γ| δ` of each other. -/
theorem norm_hol_mul_inv_sub_one_le_of_blockPair {n : ℕ} [NeZero (L * n)] {μ : Fin 4} {y : Site n}
    {V R : GField G (L * n)} {δ : ℝ}
    (hd : ∀ b ∈ Form1.bondsIn (blockPair L μ y),
      ‖(((V b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ)
    (γ : List (Bond (L * n))) (hγ : ∀ t ∈ γ, blockPair L μ y t.site ∧ blockPair L μ y t.plus) :
    ‖((V.toConfig.hol γ * (R.toConfig.hol γ)⁻¹ : GLN) : Mat) - 1‖ ≤ γ.length * δ :=
  hol_ratio V.isGaugeField_toConfig R.isGaugeField_toConfig γ fun t ht ↦
    RetainedVariational.dataExtension_oriented_ratio _ _ V.isGaugeField_toConfig
      R.isGaugeField_toConfig {w | blockPair L μ y w} (fun σ w hw hw' ↦ hd (σ, w) ⟨hw, hw'⟩) t
      (hγ t ht).1 (hγ t ht).2

omit [CompactSpace G.carrier] in
/-- **The loops of a bond `c` for two close fields** are within `6 L δ` of each other, if the fields
are within `δ` of each other on the bonds of the two blocks of `c`: a loop has at most `6 L`
bonds. -/
theorem norm_hol_lpathZ_sub_le_of_blockPair {n : ℕ} [NeZero (L * n)] (hL : Odd L) (hn : 2 ≤ n)
    {μ : Fin 4} {y : Site n} {V R : GField G (L * n)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ b ∈ Form1.bondsIn (blockPair L μ y),
      ‖(((V b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ)
    (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    ‖((V.toConfig.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') :
        GLN) : Mat) -
      R.toConfig.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ')‖ ≤
        6 * L * δ := by
  rw [← norm_mul_inv_sub_one'' (G.unitary _ (R.isGField_toConfig.hol_mem _))]
  refine (norm_hol_mul_inv_sub_one_le_of_blockPair hd _
    fun t ht ↦ blockPair_of_mem_lpathZ hL hn ht).trans ?_
  gcongr
  exact_mod_cast length_lpathZ_le hL (scaleSite L y) μ x Γ Γ'

omit [CompactSpace G.carrier] in
/-- **The loops of a close field are small**: if the loops of `c` for `R` are within `c₀` of `1`,
and `V` is within `δ` of `R` on the bonds of the two blocks of `c`, then the loops of `c` for `V`
are within `c₀ + 6 L δ` of `1`. -/
theorem _root_.CoreLean.Config.AvgLoopsAt.of_close {n : ℕ} [NeZero (L * n)] (hL : Odd L)
    (hn : 2 ≤ n) {μ : Fin 4} {y : Site n} {V R : GField G (L * n)} {c₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ b ∈ Form1.bondsIn (blockPair L μ y),
      ‖(((V b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ)
    (hR : R.toConfig.AvgLoopsAt c₀ L μ y) : V.toConfig.AvgLoopsAt (c₀ + 6 * L * δ) L μ y :=
  fun x Γ Γ' ↦ (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (norm_hol_lpathZ_sub_le_of_blockPair hL hn hδ hd x Γ Γ') (hR x Γ Γ')).trans_eq
      (add_comm _ _))

/-- **The averages of two fields from their loops and bonds** (Core, `def:average`): let the loops
of `c` for both fields lie in the ball of radius `r_G`, on which the logarithm has the Lipschitz
constant `K`, let corresponding loops be within `ε` of each other, and let the fields be within `δ`
of each other on the bonds of the two blocks of `c`.  Then `‖M(V)(c) M(R)(c)⁻¹ - 1‖ ≤ K ε + L δ`.
The factor of `δ` is the length of the straight path of `c`. -/
theorem norm_blockAverage_mul_inv_sub_one_le_of_avgLoopsAt (hr : G.IsLogRadius r) {K : NNReal}
    (hK : LipschitzOnWith K (LogM (N := N)) (Metric.closedBall 1 r)) (hL : Odd L) {n : ℕ}
    [NeZero (L * n)] (hn : 2 ≤ n) {μ : Fin 4} {y : Site n} {V R : GField G (L * n)} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hV : V.toConfig.AvgLoopsAt r L μ y) (hR : R.toConfig.AvgLoopsAt r L μ y)
    (hl : ∀ (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
      ‖((V.toConfig.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') :
          GLN) : Mat) -
        R.toConfig.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ')‖ ≤ ε)
    (hd : ∀ b ∈ Form1.bondsIn (blockPair L μ y),
      ‖(((V b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) :
    ‖(((blockAverage G hr L V μ y * (blockAverage G hr L R μ y)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
      K * ε + L * δ := by
  have hstr : ‖((V.toConfig.hol (segZ μ (scaleSite L y) (L : ℤ)) *
      (R.toConfig.hol (segZ μ (scaleSite L y) (L : ℤ)))⁻¹ : GLN) : Mat) - 1‖ ≤ L * δ := by
    have h := norm_hol_mul_inv_sub_one_le_of_blockPair hd (segZ μ (scaleSite L y) (L : ℤ))
      (blockPair_of_mem_blockPaths hL hn μ y 0).2.2.2
    rwa [length_segZ, Int.natAbs_natCast] at h
  exact norm_avg_mul_inv_sub_one_le G.lieInput_of_compactSpace hr hK (δ := ε) (δ' := L * δ)
    (g := fun x Γ ↦ V.toConfig.hol (stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
    (h := fun x ↦ V.toConfig.hol (segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ)))
    (g' := fun x Γ ↦ V.toConfig.hol (stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ)))
      (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
    (k := V.toConfig.hol (segZ μ (scaleSite L y) (L : ℤ)))
    (g₂ := fun x Γ ↦ R.toConfig.hol (stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
    (h₂ := fun x ↦ R.toConfig.hol (segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ)))
    (g₂' := fun x Γ ↦ R.toConfig.hol (stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ)))
      (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
    (k₂ := R.toConfig.hol (segZ μ (scaleSite L y) (L : ℤ)))
    (fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact V.isGField_toConfig.hol_mem _)
    (fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact R.isGField_toConfig.hol_mem _)
    (fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact hV x Γ Γ')
    (fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact hR x Γ Γ') hε
    (fun x Γ Γ' ↦ by rw [loop_eq_holZ, loop_eq_holZ]; exact hl x Γ Γ') hstr

/-- **The averages of two close fields** (Core `prop:relative-average-order`(vi) for one step):
for odd `L` there are numbers `c₀ > 0` and `C`, which depend on `L`, `G` and `r_G` only, such that
for a bond `c` of the coarse lattice and gauge fields `V`, `R` with `‖V(b) R(b)⁻¹ - 1‖ ≤ δ ≤ c₀` on
the bonds of the two blocks of `c`, if the loops of `c` for `R` are within `c₀` of `1`, then
`‖M(V)(c) M(R)(c)⁻¹ - 1‖ ≤ C δ`. -/
theorem exists_norm_blockAverage_mul_inv_sub_one_le (hr : G.IsLogRadius r) (hL : Odd L) :
    ∃ c > 0, ∃ C ≥ (0 : ℝ), ∀ {n : ℕ} [NeZero (L * n)], 2 ≤ n → ∀ (μ : Fin 4) (y : Site n)
      (V R : GField G (L * n)) {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ b ∈ Form1.bondsIn (blockPair L μ y),
        ‖(((V b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) →
      R.toConfig.AvgLoopsAt c L μ y →
        ‖(((blockAverage G hr L V μ y * (blockAverage G hr L R μ y)⁻¹ : G.carrier) : GLN) : Mat) -
          1‖ ≤ C * δ := by
  obtain ⟨K, hK⟩ := hr.exists_lipschitzOnWith_logM
  have hr₀ := hr.pos
  refine ⟨r / (1 + 6 * L), by positivity, K * (6 * L) + L, by positivity, ?_⟩
  intro n _ hn μ y V R δ hδ₀ hδ hd hR
  have hcr : r / (1 + 6 * L) * (1 + 6 * (L : ℝ)) = r := div_mul_cancel₀ _ (by positivity)
  have hcr' : r / (1 + 6 * L) ≤ r := div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hbV : V.toConfig.AvgLoopsAt r L μ y := fun x Γ Γ' ↦
    (hR.of_close hL hn hδ₀ hd x Γ Γ').trans <| by
      have : 6 * (L : ℝ) * δ ≤ 6 * L * (r / (1 + 6 * L)) := by gcongr
      linarith
  exact (norm_blockAverage_mul_inv_sub_one_le_of_avgLoopsAt hr hK hL hn (by positivity) hbV
    (fun x Γ Γ' ↦ (hR x Γ Γ').trans hcr')
    (norm_hol_lpathZ_sub_le_of_blockPair hL hn hδ₀ hd) hd).trans_eq (by ring)

/-- **The central bond of two close fields with the same average** (Core, `lem:old-tests`(i),
`eq:old-tests-central`): for odd `L` there are numbers `c₀ > 0` and `C`, which depend on `L`, `G`
and `r_G` only, with the following property.  Let `V`, `R` be gauge fields with
`‖V(b) R(b)⁻¹ - 1‖ ≤ δ ≤ c₀` on the bonds of the two blocks of a bond `c` of the coarse lattice
other than its central bond `b_0`, with `M(V)(c) = M(R)(c)`, and let the loops of `c` for `R` be
within `c₀` of `1`.  Then `‖V(b_0) R(b_0)⁻¹ - 1‖ ≤ C δ`.

The proof is the Core's: `lem:central-bond` (`exists_norm_unitCentralBond_sub_one_le`) for `V` and
the field `Ũ` which is `R` on `b_0` and `V` on the other bonds; the average of `Ũ` is close to that
of `R` (`exists_norm_blockAverage_mul_inv_sub_one_le`), which is that of `V`. -/
theorem exists_norm_unitCentralBond_sub_one_le_of_blockAverage_eq (hr : G.IsLogRadius r)
    (hL : Odd L) :
    ∃ c > 0, ∃ C ≥ (0 : ℝ), ∀ {n : ℕ} [NeZero (L * n)], 2 ≤ n → ∀ (c' : Fin 4 × Site n)
      (V R : GField G (L * n)) {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ b ∈ Form1.bondsIn (blockPair L c'.1 c'.2), b ≠ unitCentralBond L c' →
        ‖(((V b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) →
      R.toConfig.AvgLoopsAt c L c'.1 c'.2 →
      blockAverage G hr L V c'.1 c'.2 = blockAverage G hr L R c'.1 c'.2 →
        ‖(((V (unitCentralBond L c').1 (unitCentralBond L c').2 *
          (R (unitCentralBond L c').1 (unitCentralBond L c').2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
            C * δ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_blockAverage_mul_inv_sub_one_le hr hL
  obtain ⟨c₉, hc₉, -, H₉⟩ := exists_norm_unitCentralBond_sub_one_le hr hL
  refine ⟨min c₁ (min (c₉ / (1 + 6 * L)) (c₉ / (C₁ + 1))), by positivity,
    Real.pi * (L : ℝ) ^ 3 * C₁, by positivity, ?_⟩
  intro n _ hn c' V R δ hδ₀ hδ hd hR hM
  set c := min c₁ (min (c₉ / (1 + 6 * L)) (c₉ / (C₁ + 1))) with hc
  have h₁ : c ≤ c₁ := min_le_left _ _
  have h₂ : c * (1 + 6 * L) ≤ c₉ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : c * (C₁ + 1) ≤ c₉ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  -- the field `Ũ`
  classical
  set U' : GField G (L * n) := fun σ w ↦ if (σ, w) = unitCentralBond L c' then R σ w else V σ w
    with hU'
  have hbU' : U' (unitCentralBond L c').1 (unitCentralBond L c').2 =
      R (unitCentralBond L c').1 (unitCentralBond L c').2 := ite_eq_left rfl
  have hd' : ∀ b ∈ Form1.bondsIn (blockPair L c'.1 c'.2),
      ‖(((U' b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ := fun b hbc ↦ by
    by_cases hb : b = unitCentralBond L c'
    · rw [show U' b.1 b.2 = R b.1 b.2 from ite_eq_left hb, mul_inv_cancel]
      simpa using hδ₀
    · rw [show U' b.1 b.2 = V b.1 b.2 from ite_eq_right hb]
      exact hd b hbc hb
  -- the loops of `Ũ`
  have hloop : U'.toConfig.AvgLoopsAt c₉ L c'.1 c'.2 := fun x Γ Γ' ↦
    (hR.of_close hL hn hδ₀ hd' x Γ Γ').trans (by nlinarith)
  -- the averages
  have hav := H₁ hn c'.1 c'.2 U' R hδ₀ (hδ.trans h₁) hd' fun x Γ Γ' ↦ (hR x Γ Γ').trans h₁
  have hav' : ‖(((blockAverage G hr L V c'.1 c'.2 * (blockAverage G hr L U' c'.1 c'.2)⁻¹ :
      G.carrier) : GLN) : Mat) - 1‖ ≤ C₁ * δ := by
    refine le_of_eq_of_le ?_ hav
    have e : (((blockAverage G hr L V c'.1 c'.2 * (blockAverage G hr L U' c'.1 c'.2)⁻¹ :
        G.carrier) : GLN)) = ((blockAverage G hr L U' c'.1 c'.2 *
          (blockAverage G hr L R c'.1 c'.2)⁻¹ : G.carrier) : GLN)⁻¹ := by
      rw [hM, ← Subgroup.coe_inv, mul_inv_rev, inv_inv]
    rw [e, norm_inv_sub_one' (G.unitary _ (Subtype.prop _))]
  have h := H₉ hn c' V U' (fun b _ hb ↦ (ite_eq_right hb).symm) hloop
    (hav'.trans (by nlinarith))
  rw [hbU'] at h
  refine h.trans ?_
  rw [mul_assoc _ C₁]
  gcongr

/-! ### The central bonds of a step -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The central bond of `c` is the only central bond in the two blocks of `c`** (Core, the proof
of `lem:old-tests`(i), "The central bonds": "the bonds of `T^{(n)}` with both ends in them, other
than `b_0`, belong to `(□''^{∼2})^*`"): the ends of the central bond of `c'` lie in the blocks of
the ends of `c'`. -/
theorem centralBondAt_mem_bondsWithin_bondCells_iff {c c' : Fin 4 × Site (S.cellNum (n + 1))} :
    S.centralBondAt n hn c' ∈ S.bondsWithin n (by omega) (S.bondCells hn c) ↔ c' = c := by
  have key : ∀ y : Site (S.cellNum (n + 1)), (S.cells (n + 1) hn).centre y ∈ S.bondCells hn c ↔
      y = c.2 ∨ y = c.2 + unit _ c.1 := fun y ↦
    mem_bondCells.trans (by rw [CubeGrid.cubeOf_centre (g := S.cells (n + 1) hn) y]; rfl)
  refine (centralBondAt_mem_bondsWithin_iff (S.isUnion_bondCells hn c)).trans
    (mem_bondsWithin.trans ((and_congr (key _) (key _)).trans ?_))
  refine ⟨fun h ↦ bond_eq_of_ends_eq (S.three_le_cellNum_succ hn) h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨Or.inl rfl, Or.inr rfl⟩

end Scales

/-- **The central bond of two close fields of `T^{(n)}` with the same average** (Core,
`lem:old-tests`(i), `eq:old-tests-central`): there are numbers `c₀ > 0` and `C`, which depend on
`L`, `G` and `r_G` only, with the following property.  Let `V`, `R` be gauge fields of `T^{(n)}`
with `‖V(b) R(b)⁻¹ - 1‖ ≤ δ ≤ c₀` on the bonds with both ends in the two blocks of a bond `c` of
`T^{(n+1)}` other than its central bond `b_0`, with `M(V)(c) = M(R)(c)`, and let the plaquettes of
`R` with corners in these blocks be at most `c₀`.  Then `‖V(b_0) R(b_0)⁻¹ - 1‖ ≤ C δ`.  The loops of
`c` for `R` are small by `lem:average-domain`(i) (`Scales.avgLoopsAt_of_plaqDev_le`). -/
theorem exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ > 0, ∃ C ≥ (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n + 1 ≤ S.k)
      (c : Fin 4 × Site (S.cellNum (n + 1))) (V R : GField G (S.cellNum n)) {δ : ℝ},
      0 ≤ δ → δ ≤ c₀ →
      (∀ b ∈ S.bondsWithin n (by omega) (S.bondCells hn c), b ≠ S.centralBondAt n hn c →
        ‖(((V b.1 b.2 * (R b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) →
      (∀ p : Site (S.cellNum n) × Fin 4 × Fin 4,
        DomainSeq.plaqCornerSites n (by omega) p ⊆ S.bondCells hn c → (plaqDev R p : ℝ) ≤ c₀) →
      stepAverage S hr n hn V c.1 c.2 = stepAverage S hr n hn R c.1 c.2 →
        ‖(((V (S.centralBondAt n hn c).1 (S.centralBondAt n hn c).2 *
          (R (S.centralBondAt n hn c).1 (S.centralBondAt n hn c).2)⁻¹ : G.carrier) : GLN) : Mat) -
            1‖ ≤ C * δ := by
  by_cases hL : Odd L
  swap
  · exact ⟨1, one_pos, 0, le_rfl, fun {S} hS ↦ absurd (hS ▸ S.odd_L) hL⟩
  obtain ⟨c₁, hc₁, C, hC, h⟩ := exists_norm_unitCentralBond_sub_one_le_of_blockAverage_eq hr hL
  have hden : 0 < Real.sqrt N * (4 * (L : ℝ) ^ 2) + 1 := by positivity
  refine ⟨min c₁ (c₁ / (Real.sqrt N * (4 * (L : ℝ) ^ 2) + 1)), by positivity, C, hC, ?_⟩
  intro S hS n hn c V R δ hδ₀ hδ hd hP hM
  subst hS
  set c₀ := min c₁ (c₁ / (Real.sqrt N * (4 * (S.L : ℝ) ^ 2) + 1)) with hc₀
  have hc₀₀ : 0 < c₀ := by positivity
  have hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * c₀) ≤ c₁ := by
    have := (le_div_iff₀ hden).1 (min_le_right c₁ _ : c₀ ≤ _)
    nlinarith
  have e := (S.L_mul_cellNum_succ (j := n) (by omega)).symm
  have hcast : ∀ w : Site (S.L * S.cellNum (n + 1)),
      w.cast e.symm = fun σ ↦ ((w σ).val : ZMod (S.cellNum n)) :=
    fun w ↦ Site.cast_eq_natCast_val ..
  have hloops := S.avgLoopsAt_of_plaqDev_le hn (S.isUnion_bondCells hn c) le_rfl (V := R) hc₀₀.le
    hsmall c.1 c.2 (S.centre_mem_bondCells_left hn c) (S.centre_mem_bondCells_right hn c) hP
  have key := h (S.two_le_cellNum _) c (V.cast e) (R.cast e) hδ₀ (hδ.trans (min_le_left _ _))
    (fun ⟨σ, w⟩ ⟨hw, hw'⟩ hb ↦ ?_) hloops hM
  · rwa [GField.cast_apply_eq, GField.cast_apply_eq] at key
  · rw [GField.cast_apply_eq, GField.cast_apply_eq]
    refine hd (σ, w.cast e.symm) (Scales.mem_bondsWithin.2 ⟨?_, ?_⟩) fun hb' ↦ hb ?_
    · rw [hcast]
      exact S.centre_natCast_val_mem_bondCells hn hw
    · have h' := S.centre_natCast_val_mem_bondCells hn hw'
      rwa [← hcast, Site.cast_add_unit] at h'
    · exact Prod.ext (congrArg Prod.fst hb' : σ = _)
        (Site.cast_injective _ (congrArg Prod.snd hb' : w.cast e.symm = _))

/-- **The average determines the central bond** (Core, `lem:central-bond`; the case `δ = 0` of
`exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq`): there is a number `c₀ > 0`, which depends
on `L`, `G` and `r_G` only, with the following property.  Let `V`, `R` be gauge fields of `T^{(n)}`
which agree on the bonds with both ends in the two blocks of a bond `c` of `T^{(n+1)}` other than
its central bond `b_0`, with `M(V)(c) = M(R)(c)`, and let the plaquettes of `R` with corners in
these blocks be at most `c₀`.  Then `V(b_0) = R(b_0)`. -/
theorem exists_apply_centralBondAt_eq_of_stepAverage_eq (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ > 0, ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n + 1 ≤ S.k)
      (c : Fin 4 × Site (S.cellNum (n + 1))) (V R : GField G (S.cellNum n)),
      (∀ b ∈ S.bondsWithin n (by omega) (S.bondCells hn c), b ≠ S.centralBondAt n hn c →
        V b.1 b.2 = R b.1 b.2) →
      (∀ p : Site (S.cellNum n) × Fin 4 × Fin 4,
        DomainSeq.plaqCornerSites n (by omega) p ⊆ S.bondCells hn c → (plaqDev R p : ℝ) ≤ c₀) →
      stepAverage S hr n hn V c.1 c.2 = stepAverage S hr n hn R c.1 c.2 →
        V (S.centralBondAt n hn c).1 (S.centralBondAt n hn c).2 =
          R (S.centralBondAt n hn c).1 (S.centralBondAt n hn c).2 := by
  obtain ⟨c₀, hc₀, C, -, h⟩ := exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq hr L
  refine ⟨c₀, hc₀, fun {S} hS {n} hn c V R hVR hP hM ↦ ?_⟩
  have key := h hS hn c V R le_rfl hc₀.le (fun b hb hne ↦ ?_) hP hM
  · rw [mul_zero] at key
    exact mul_inv_eq_one.1
      (Subtype.ext (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 key))))
  · rw [hVR b hb hne, mul_inv_cancel]
    simp

end WilsonLoop

end CoreLean
