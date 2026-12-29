module

public import CoreLean.WilsonLoop.Core.LevelSums
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbol
public import CoreLean.WilsonLoop.Core.ScalesCellCentres
public import CoreLean.WilsonLoop.Core.TorusCharacters

/-!
# Plane waves along a coarser lattice

The translations of a coarse lattice `T^{(i)}` act on the fields of a finer lattice through the
centres of their cells (`Scales.cellCentreHom`): on the fine lattice `(ℤ/K)^d` the point
`a ∈ (ℤ/K')^d` of `T^{(i)}`, `K = rK'`, is the point `ra` (`Scales.cellCentreHom_apply`).
Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level decompose under the
translations of `T^{(k)}`, and the sum over the cosets of `T^{(k)}` is the sum over `l` of the
sums of the level at the external momentum `p₀ + l`, over the quasi-momenta of the level which lie
above the quasi-momenta of `T^{(k)}` outside `ℤp₀`".  This file gives the two facts about plane
waves which this rests on.

* **A fine plane wave read along the coarse lattice is the plane wave of the reduced label**:
  `e^{iθ·(ra)} = e^{i(rθ)·a}`, the plane wave of `θ mod K'` (`planeWave_natCast_mul_val`,
  `Scales.planeWave_comp_cellCentreHom`).  So the fine quasi-momenta above a coarse one `p`
  are the aliases of `p`.
* **The quasi-momenta above `ℤp` lie on a fixed lattice**: if the fine plane wave of `s` read
  along the coarse lattice is a multiple of that of `θ`, then the momentum of `s` is
  `k θ` modulo `(2π/r)ℤ^d` (`torusMomentum_sub_zsmul_mem_torusMomenta_of_castHom`).  So for a
  momentum `θ` of a fixed torus, the quasi-momenta above `ℤp` lie in a lattice which does not
  depend on the side of the torus: the "set of points which does not depend on `m`" of the source.

The average of the fields over the translations `φ(τ)` of the coarse lattice with `e^{ip·τ} = 1`
(`kerAverage`) generalises the average `planeWaveAverage` over `T_p` on the lattice of `p` itself;
it fixes the plane waves above `p` (`kerAverage_mulVec_planeWaveField`), so that it does not change
the symbols at them (`planeWaveSymbol_comp_kerAverage`).

## Main definitions

* `CoreLean.WilsonLoop.kerAverage E φ ψ₀`: the average of the fields over `φ(ker ψ₀)`.

## Main statements

* `CoreLean.WilsonLoop.planeWave_natCast_mul_val`: `e^{iθ·(ra)} = e^{i(θ mod K')·a}`.
* `CoreLean.WilsonLoop.torusMomentum_sub_zsmul_mem_torusMomenta_of_castHom`: labels whose
  reductions are `k` times that of `θ` have momenta `kθ` modulo `(2π/r)ℤ^d`.
* `CoreLean.WilsonLoop.Scales.cellCentreHom_apply`: the centre of the cell of `a ∈ T^{(i)}` on
  `T^{(j)}` is `L^{i-j} a`.
* `CoreLean.WilsonLoop.Scales.planeWave_comp_cellCentreHom`: a plane wave of `T^{(j)}` read along
  `T^{(i)}` is the plane wave of the reduced label.
* `CoreLean.WilsonLoop.Scales.exists_torusMomentum_sub_zsmul_mem_torusMomenta`: the quasi-momenta
  of `T^{(j)}` above the multiples of a coarse one lie on a lattice `(2π/L^{i-j})ℤ^4`.
* `CoreLean.WilsonLoop.planeWaveSymbol_comp_kerAverage`: the average does not change the symbols at
  the plane waves above `p`.
* `CoreLean.WilsonLoop.kerAverage_eq_self`: the average fixes the fields invariant under the
  translations it averages over.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-sec:symbols`
  ("Cosets").
-/

@[expose] public section

open Finset Matrix EuclideanSpace
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Plane waves read along a scaling -/

section Scaling

variable {d K K' r : ℕ} [NeZero K] [NeZero K']

/-- **A fine plane wave read along the scaling by `r` is the plane wave of the reduced label**: on
`(ℤ/K)^d` with `K = rK'`, `e^{2πi θ·(ra)/K} = e^{2πi θ·a/K'}` for `a ∈ (ℤ/K')^d`, that is
`ψ_θ(ra) = ψ_{θ mod K'}(a)`. -/
theorem planeWave_natCast_mul_val (h : r * K' = K) (θ : Fin d → ZMod K) (a : Fin d → ZMod K') :
    planeWave θ (fun μ ↦ ((r * (a μ).val : ℕ) : ZMod K)) =
      planeWave (fun μ ↦ ZMod.castHom (Dvd.intro_left r h) (ZMod K') (θ μ)) a := by
  subst h
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (NeZero.ne (r * K')))
  have h₁ : θ ⬝ᵥ (fun μ ↦ ((r * (a μ).val : ℕ) : ZMod (r * K'))) =
      (((r * ∑ μ, (θ μ).val * (a μ).val : ℕ) : ℤ) : ZMod (r * K')) := by
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_sum, dotProduct, mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val (θ μ)]
    ring
  have h₂ : (fun μ ↦ ZMod.castHom (Dvd.intro_left r rfl) (ZMod K') (θ μ)) ⬝ᵥ a =
      (((∑ μ, (θ μ).val * (a μ).val : ℕ) : ℤ) : ZMod K') := by
    rw [Int.cast_natCast, Nat.cast_sum, dotProduct]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val (a μ), ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [planeWave_apply, planeWave_apply, h₁, h₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- **Labels whose reductions are `k` times that of `θ` have momenta `kθ` modulo `(2π/r)ℤ^ι`**: on
`(ℤ/K)^ι` with `K = rK'`, if `s mod K' = k (θ mod K')`, then `p_s - k p_θ ∈ (2π/r)ℤ^ι`, the
momenta of the torus of side `r` (`torusMomenta`). -/
theorem torusMomentum_sub_zsmul_mem_torusMomenta_of_castHom {ι : Type*} (h : r * K' = K)
    {s θ : ι → ZMod K} {k : ℤ}
    (hs : (fun μ ↦ ZMod.castHom (Dvd.intro_left r h) (ZMod K') (s μ)) =
      k • fun μ ↦ ZMod.castHom (Dvd.intro_left r h) (ZMod K') (θ μ)) :
    torusMomentum s - k • torusMomentum θ ∈ torusMomenta ι r := by
  have : NeZero r := ⟨left_ne_zero_of_mul (h ▸ NeZero.ne K)⟩
  set u := s - k • θ
  have hu : torusMomentum u ∈ torusMomenta ι r := by
    refine mem_cubicLattice.2 fun i ↦ ?_
    have hi : ZMod.castHom (Dvd.intro_left r h) (ZMod K') (u i) = 0 := by
      have := congrFun hs i
      simp only [Pi.smul_apply] at this
      rw [show u i = s i - k • θ i from rfl, map_sub, map_zsmul, this, sub_self]
    obtain ⟨t, ht⟩ : (K' : ℤ) ∣ (u i).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hi, ← map_intCast
        (ZMod.castHom (Dvd.intro_left r h) (ZMod K')), ZMod.coe_valMinAbs]
    refine ⟨t, ?_⟩
    have hK' : (K' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K')
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    rw [torusMomentum_apply, ht, ← h]
    push_cast
    field_simp
  have hπ := cubicLattice_le_cubicLattice_div_natCast (ι := ι) (a := π) r
    (torusMomentum_add_zsmul_sub_mem_cubicLattice u θ k)
  rw [show u + k • θ = s by simp [u]] at hπ
  convert add_mem hπ hu using 1
  abel

end Scaling

/-! ### The centres of the cells on the fine lattice -/

namespace Scales

variable (S : Scales) {i j : ℕ}

/-- **The centre of the cell of a point of `T^{(i)}` on `T^{(j)}` is `L^{i-j}` times the point**:
`cellCentreHom` from `T^{(i)}` to `T^{(j)}`, `j ≤ i`, is `a ↦ L^{i-j} a`. -/
theorem cellCentreHom_apply (hji : j ≤ i) (hi : i ≤ S.k) (a : Site (S.cellNum i)) (μ : Fin 4) :
    S.cellCentreHom hji hi a μ = ((S.L ^ (i - j) * (a μ).val : ℕ) : ZMod (S.cellNum j)) := by
  refine congrFun ((S.eq_cellCentreHom_iff
    (x := fun ν ↦ ((S.L ^ (i - j) * (a ν).val : ℕ) : ZMod (S.cellNum j)))).2
      (funext fun ν ↦ ?_)).symm μ
  simp only [CubeGrid.centre, blockCtr, cells_side]
  change ((S.L ^ j * ((S.L ^ (i - j) * (a ν).val : ℕ) : ZMod (S.cellNum j)).val : ℕ) :
    ZMod S.size) = _
  rw [ZMod.val_natCast, ← Nat.mul_mod_mul_left,
    S.L_pow_mul_cellNum ((hji.trans hi).trans (Nat.le_add_left _ _)), ZMod.natCast_mod,
    ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hji]
  rfl

/-- **A plane wave of `T^{(j)}` read along the translations of `T^{(i)}` is the plane wave of the
reduced label**: `ψ_θ ∘ L^{i-j} = ψ_{θ mod cellNum i}` (`planeWave_natCast_mul_val`). -/
theorem planeWave_comp_cellCentreHom (hji : j ≤ i) (hi : i ≤ S.k) (θ : Site (S.cellNum j)) :
    (planeWave θ).compAddMonoidHom (S.cellCentreHom hji hi) =
      planeWave (fun μ ↦ ZMod.castHom (S.cellNum_dvd_cellNum hji (hi.trans (Nat.le_add_left _ _)))
        (ZMod (S.cellNum i)) (θ μ)) := by
  ext a
  rw [AddChar.compAddMonoidHom_apply,
    show S.cellCentreHom hji hi a = _ from funext (S.cellCentreHom_apply hji hi a)]
  exact planeWave_natCast_mul_val (S.L_pow_sub_mul_cellNum hji (hi.trans (Nat.le_add_left _ _)))
    θ a

/-- **The quasi-momenta of `T^{(j)}` above the multiples of a coarse quasi-momentum lie on a fixed
lattice**: if the plane wave of `s` read along the translations of `T^{(i)}` is a multiple of that
of `θ`, then `p_s - k p_θ ∈ (2π/L^{i-j})ℤ^4` for some `k ∈ ℤ`
(`torusMomentum_sub_zsmul_mem_torusMomenta_of_castHom`). -/
theorem exists_torusMomentum_sub_zsmul_mem_torusMomenta (hji : j ≤ i) (hi : i ≤ S.k)
    {s θ : Site (S.cellNum j)}
    (h : (planeWave s).compAddMonoidHom (S.cellCentreHom hji hi) ∈
      AddSubgroup.zmultiples ((planeWave θ).compAddMonoidHom (S.cellCentreHom hji hi))) :
    ∃ k : ℤ, torusMomentum s - k • torusMomentum θ ∈ torusMomenta (Fin 4) (S.L ^ (i - j)) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  rw [planeWave_comp_cellCentreHom, planeWave_comp_cellCentreHom, ← planeWaveAddEquiv_apply,
    ← planeWaveAddEquiv_apply, ← map_zsmul, planeWaveAddEquiv.injective.eq_iff] at hk
  exact ⟨k, torusMomentum_sub_zsmul_mem_torusMomenta_of_castHom
    (S.L_pow_sub_mul_cellNum hji (hi.trans (Nat.le_add_left _ _))) hk.symm⟩

end Scales

/-! ### The average over the translations of a coarser lattice -/

section KerAverage

variable {K : ℕ} [NeZero K] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [AddCommGroup H]

/-- **The average of the fields over the translations `φ(τ)` with `ψ₀(τ) = 1`** (Supplement
`S-sec:symbols`, "Cosets", for the translations of a coarser lattice read on the lattice of the
fields through `φ`): the projection onto the fields invariant under `φ(ker ψ₀)`.  For `φ` the
identity and `ψ₀` the plane wave of `q` it is `planeWaveAverage` (`kerAverage_id_planeWave`). -/
def kerAverage (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) :
    (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) :=
  fieldMatrixMap E (translationAverage (ψ₀.ker.map φ))

/-- On the lattice of the plane wave itself the average is `planeWaveAverage`. -/
theorem kerAverage_id_planeWave (q : Site K) :
    kerAverage E (AddMonoidHom.id _) (planeWave q) = planeWaveAverage E q := by
  rw [kerAverage, AddSubgroup.map_id, planeWaveAverage]

variable {E}

/-- **The average over `φ(ker ψ₀)` fixes the plane waves above `ψ₀`**: if `ψ_θ ∘ φ = ψ₀`, the
average fixes `c e^{iθ·y}`. -/
theorem translationAverage_map_mulVec_planeWaveField {φ : H →+ Site K} {ψ₀ : AddChar H ℂ}
    {θ : Site K} (hθ : (planeWave θ).compAddMonoidHom φ = ψ₀) (c : Fin 4 → ℂ) :
    (translationAverage (ψ₀.ker.map φ)).map (↑) *ᵥ planeWaveField θ c = planeWaveField θ c :=
  translationAverage_mulVec_planeWaveField _ (fun s hs ↦ by
    obtain ⟨τ, hτ, rfl⟩ := AddSubgroup.mem_map.1 hs
    rw [← AddChar.compAddMonoidHom_apply, hθ]
    exact AddChar.mem_ker.1 hτ) c

/-- **The average over `φ(ker ψ₀)` does not change the symbols at the plane waves above `ψ₀`**:
for `F` of class `C²` at `0` and `ψ_θ ∘ φ = ψ₀`, `F ∘ kerAverage` and `F` have the same symbol at
`θ`. -/
theorem planeWaveSymbol_comp_kerAverage {F : (Fin 4 × Site K → E) → ℝ} (hF : ContDiffAt ℝ 2 F 0)
    {φ : H →+ Site K} {ψ₀ : AddChar H ℂ} {θ : Site K}
    (hθ : (planeWave θ).compAddMonoidHom φ = ψ₀) :
    planeWaveSymbol (F ∘ kerAverage E φ ψ₀) θ = planeWaveSymbol F θ :=
  planeWaveSymbol_comp_fieldMatrixMap hF (translationAverage_map_mulVec_planeWaveField hθ)

/-- **The average over `φ(ker ψ₀)` fixes the fields invariant under the translations `T_θ` of a
plane wave above `ψ₀`**: if `ψ_θ ∘ φ = ψ₀`, then `φ(ker ψ₀) ⊆ ker ψ_θ`, so that the average over
`φ(ker ψ₀)` of the average `P_θ B` over `ker ψ_θ` is `P_θ B`. -/
theorem kerAverage_planeWaveAverage {φ : H →+ Site K} {ψ₀ : AddChar H ℂ} {θ : Site K}
    (hθ : (planeWave θ).compAddMonoidHom φ = ψ₀) (B : Fin 4 × Site K → E) :
    kerAverage E φ ψ₀ (planeWaveAverage E θ B) = planeWaveAverage E θ B := by
  refine fieldMatrixMap_translationAverage_of_forall fun s hs b ↦ ?_
  obtain ⟨τ, hτ, rfl⟩ := AddSubgroup.mem_map.1 hs
  refine fieldMatrixMap_translationAverage_add_of_mem B (AddChar.mem_ker.2 ?_) b
  rw [← AddChar.compAddMonoidHom_apply, hθ]
  exact AddChar.mem_ker.1 hτ

/-- **The average over `φ(ker ψ₀)` fixes the fields invariant under the translations of
`φ(ker ψ₀)`.** -/
theorem kerAverage_eq_self {φ : H →+ Site K} {ψ₀ : AddChar H ℂ} {B : Fin 4 × Site K → E}
    (hB : ∀ τ ∈ ψ₀.ker, (LatticeSymm.translation (φ τ)).fieldEquiv E B = B) :
    kerAverage E φ ψ₀ B = B :=
  fieldMatrixMap_translationAverage_of_forall fun _ hs ↦ by
    obtain ⟨τ, hτ, rfl⟩ := AddSubgroup.mem_map.1 hs
    exact LatticeSymm.fieldEquiv_translation_eq_self_iff.1 (hB τ hτ)

/-- **The average over `φ(ker ψ₀)` is invariant under the translations of `φ(ker ψ₀)`.** -/
theorem fieldEquiv_translation_kerAverage {φ : H →+ Site K} {ψ₀ : AddChar H ℂ} {τ : H}
    (hτ : τ ∈ ψ₀.ker) (B : Fin 4 × Site K → E) :
    (LatticeSymm.translation (φ τ)).fieldEquiv E (kerAverage E φ ψ₀ B) = kerAverage E φ ψ₀ B :=
  fieldEquiv_translation_fieldMatrixMap_translationAverage (AddSubgroup.mem_map_of_mem φ hτ) B

/-- **The average over the translations of a subgroup commutes with all the translations** of the
torus. -/
theorem fieldMatrixMap_translationAverage_fieldEquiv_translation (S : AddSubgroup (Site K))
    (a : Site K) (B : Fin 4 × Site K → E) :
    fieldMatrixMap E (translationAverage S) ((LatticeSymm.translation a).fieldEquiv E B) =
      (LatticeSymm.translation a).fieldEquiv E (fieldMatrixMap E (translationAverage S) B) := by
  funext b
  rw [LatticeSymm.fieldEquiv_translation]
  change _ = (1 : ℝ) • fieldMatrixMap E (translationAverage S) B (b.1, -a + b.2)
  simp only [fieldMatrixMap_translationAverage_apply, AddSubgroup.average_apply, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change (1 : ℝ) • B (b.1, -a + (b.2 - s)) = _
  rw [one_smul, add_sub_assoc]

/-- **The average over `φ(ker ψ₀)` commutes with all the translations** of the torus. -/
theorem kerAverage_fieldEquiv_translation (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (a : Site K)
    (B : Fin 4 × Site K → E) :
    kerAverage E φ ψ₀ ((LatticeSymm.translation a).fieldEquiv E B) =
      (LatticeSymm.translation a).fieldEquiv E (kerAverage E φ ψ₀ B) :=
  fieldMatrixMap_translationAverage_fieldEquiv_translation _ a B

/-- **A matrix acting on the bonds commutes with a linear map of the values**, applied at every
bond: `A (T ∘ B) = T ∘ A B`. -/
theorem fieldMatrixMap_comp_linearMap {β : Type*} [Fintype β] (A : Matrix β β ℝ) (T : E →ₗ[ℝ] E)
    (B : β → E) :
    fieldMatrixMap E A (T ∘ B) = T ∘ fieldMatrixMap E A B := by
  funext b
  simp only [fieldMatrixMap_apply, Function.comp_apply, map_sum, map_smul]

/-- **The average over `φ(ker ψ₀)` commutes with a linear map of the values**, applied at every
bond: `⟨T ∘ B⟩ = T ∘ ⟨B⟩` (`fieldMatrixMap_comp_linearMap`). -/
theorem kerAverage_comp_linearMap (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (T : E →ₗ[ℝ] E)
    (B : Fin 4 × Site K → E) :
    kerAverage E φ ψ₀ (T ∘ B) = T ∘ kerAverage E φ ψ₀ B :=
  fieldMatrixMap_comp_linearMap _ T B

/-- **The average over `φ(ker ψ₀)` commutes with the constant gauge transformations** of the
fields, `⟨Ad_w B⟩ = Ad_w ⟨B⟩` (`kerAverage_comp_linearMap`). -/
theorem kerAverage_adField {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (φ : H →+ Site K)
    (ψ₀ : AddChar H ℂ) (w : G.carrier) (B : Fin 4 × Site K → GaugeGroup.LieSpace hG) :
    kerAverage _ φ ψ₀ (adField hG _ w B) = adField hG _ w (kerAverage _ φ ψ₀ B) :=
  kerAverage_comp_linearMap φ ψ₀ (GaugeGroup.LieSpace.adHom hG w).toLinearEquiv.toLinearMap B

end KerAverage

end CoreLean.WilsonLoop
