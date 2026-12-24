module

public import CoreLean.UnitFormLong
public import CoreLean.BlockInverseRefInst
public import CoreLean.ParametrixI

@[expose] public section

/-! # `lem:unit-form-walks`(ii): the truncated operator `F^U_□`

For a family of walk terms on the data with the exponent `0`, a set `Y` of sites, the indices `s = {ι | X(ω(ι)) ⊂ Y}`,
a set `T` of bonds and `x ∈ ℝ`, the operator `F = 1_T(x + Σ_s𝒦_ι)1_T` is defined at the pairs admissible on `Y`, depends
on the pair on `Y` only, is holomorphic in the `𝔤^c`-valued variables and covariant (`unitF_parts`, from `trunc_summable`,
`trunc_local`, `trunc_analytic`, `trunc_cov`; the term `x1_T` is constant and commutes with the gauge action).
`entry_diff_trunc`: at bonds `c, c'` of `T ⊂ B`, the entries of `1_T(xR + K)1_T - 1_T(x + Σ)1_T` are those of
`1_BK1_B - 1_BΣ1_B` if `R` fixes `δ_{c'}Z`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {δ : ℝ}
  {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

variable (S) in
/-- **`F = 1_T(x + Σ_s𝒦_ι)1_T`.** -/
def unitF (T : Set (LBond S)) (x : ℝ) {I : Type*} (s : Set I) (K : I → Quad S N → Dat) (Φ : Quad S N) : Dat :=
  (restrBonds (N := N) T).comp (((x : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
    ∑' ι : s, K ι.1 Φ).comp (restrBonds (N := N) T))

/-- `F = x1_T1_T + 1_T(Σ_s𝒦_ι)1_T`. -/
lemma unitF_eq (T : Set (LBond S)) (x : ℝ) (s : Set I) (Φ : Quad S N) :
    unitF S T x s K Φ = (restrBonds (N := N) T).comp (((x : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat)).comp
      (restrBonds (N := N) T)) + (restrBonds (N := N) T).comp ((∑' ι : s, K ι.1 Φ).comp (restrBonds (N := N) T)) := by
  rw [unitF, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

open Classical in
/-- **`F` depends on the pair on `Y` only.** -/
lemma unitF_local (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K)
    (Y : Set (Site (SequenceAverages.N0 S))) (T : Set (LBond S)) (x : ℝ) (Φ Φ' : Quad S N) (h : Φ.EqOn Φ' Y) :
    unitF S T x {ι : I | (ω ι).X ⊆ Y} K Φ = unitF S T x {ι : I | (ω ι).X ⊆ Y} K Φ' := by
  rw [unitF_eq, unitF_eq, trunc_local hK _ Y (fun ι h => h) Φ Φ' h]

open Classical in
/-- **`F` is holomorphic** in the `𝔤^c`-valued variables at the pairs admissible on `Y`. -/
theorem unitF_analytic (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (h𝔔 : IsLocalDomains G 𝔔)
    (Y : Set (Site (SequenceAverages.N0 S))) (T : Set (LBond S)) (x : ℝ) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hv : ∀ w, LieCQuad G (v + φ w)) (hΦ : Admissible hD RW 𝔔 Y (Quad.move U v)) :
    AnalyticAt ℂ (fun w => unitF S T x {ι : I | (ω ι).X ⊆ Y} K (Quad.move U (v + φ w))) 0 := by
  refine ((analyticAt_const (v := (restrBonds (N := N) T).comp (((x : ℂ) • ContinuousLinearMap.id ℂ
    (LBond S → Mat)).comp (restrBonds (N := N) T)))).add (trunc_analytic hRM hδ hK h𝔔 {ι : I | (ω ι).X ⊆ Y} Y
    (fun ι h => h) T U v φ hv hΦ)).congr (Filter.Eventually.of_forall fun w => ?_)
  exact (unitF_eq T x _ _).symm

open Classical in
/-- **`F` is covariant** at the pairs admissible on `Y` which a gauge transformation maps to such pairs. -/
theorem unitF_cov (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K)
    (Y : Set (Site (SequenceAverages.N0 S))) (T : Set (LBond S)) (x : ℝ) (Φ : Quad S N)
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hΦ : Admissible hD RW 𝔔 Y Φ) (hΦu : Admissible hD RW 𝔔 Y (Φ.gauge u)) (f : LBond S → Mat) :
    unitF S T x {ι : I | (ω ι).X ⊆ Y} K (Φ.gauge u) ((dataKind S).act u f) =
      (dataKind S).act u (unitF S T x {ι : I | (ω ι).X ⊆ Y} K Φ f) := by
  have hc := trunc_cov hRM hδ hK {ι : I | (ω ι).X ⊆ Y} Y (fun ι h => h) T Φ u hu hΦ hΦu f
  -- the term `x1_T1_T` commutes with the gauge action
  have hx : restrBonds (N := N) T ((x : ℂ) • restrBonds (N := N) T ((dataKind S).act u f)) =
      (dataKind S).act u (restrBonds (N := N) T ((x : ℂ) • restrBonds (N := N) T f)) := by
    rw [restr_act, map_smul, map_smul, restr_act, ← actL_apply, ← actL_apply, map_smul]
  rw [unitF_eq, unitF_eq]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  rw [hc, hx, ← actL_apply, ← actL_apply, ← actL_apply, map_add]

open Classical in
/-- **The entries of `1_T(xR + K)1_T - 1_T(x + Σ)1_T` on `T ⊂ B`** are those of `1_BK1_B - 1_BΣ1_B`, if `R` fixes
`δ_{c'}Z`. -/
lemma entry_diff_trunc (T B : Set (LBond S)) (Rop Kop Sop : Dat) (x : ℂ) {c c' : LBond S} (hc : c ∈ T)
    (hc' : c' ∈ T) (hcB : c ∈ B) (hcB' : c' ∈ B) (Z : Mat) (hRf : Rop (Pi.single c' Z) = Pi.single c' Z) :
    entry ((restrBonds T).comp ((x • Rop + Kop).comp (restrBonds T))) c c' Z -
      entry ((restrBonds T).comp ((x • ContinuousLinearMap.id ℂ (LBond S → Mat) + Sop).comp (restrBonds T))) c c' Z =
    entry ((restrBonds B).comp (Kop.comp (restrBonds B)) - (restrBonds B).comp (Sop.comp (restrBonds B))) c c' Z := by
  have e1 := entry_restr_mem T (x • Rop + Kop) hc hc' Z
  have e2 := entry_restr_mem T (x • ContinuousLinearMap.id ℂ (LBond S → Mat) + Sop) hc hc' Z
  have e3 := entry_restr_mem B Kop hcB hcB' Z
  have e4 := entry_restr_mem B Sop hcB hcB' Z
  have esub : entry ((restrBonds B).comp (Kop.comp (restrBonds B)) - (restrBonds B).comp (Sop.comp (restrBonds B)))
      c c' Z = entry ((restrBonds B).comp (Kop.comp (restrBonds B))) c c' Z -
        entry ((restrBonds B).comp (Sop.comp (restrBonds B))) c c' Z := rfl
  rw [e1, e2, esub, e3, e4]
  unfold entry
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, hRf,
    Pi.add_apply, Pi.smul_apply]
  abel

end WalkFamilies
end CoreLean

end
