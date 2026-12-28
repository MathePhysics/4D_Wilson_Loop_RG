module

public import CoreLean.PW2
public import CoreLean.VW2a
public import CoreLean.VW3d4
public import CoreLean.VW4d1

@[expose] public section

/-! # `lem:vertex-walks`(ii): the products

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10208–10215), the four groups of terms, for abstract families
with their expansions (`FamX`) on the quadruples of a set `P` admissible on the torus:
* `𝓜_□λ_ι(A)`: the terms (c) after the family of `λ_A` (whose output, a field with its Laplacian, is read as a field);
* `G'^T_ωθ_□(λ_ι(A))`: the transposed walks after `π` and the terms `ℒ^{0,λ}_□`, the scalar walks of
  `D^*_μ` (with the factor `c₃`) after `π` and `ℒ^{μ,λ}_□`, and the transposed walks of `Δ_𝐔` (with the factor `c₄`)
  after the terms (d), each after the family of `λ_A`;
* `G'^T_ωθ_□(A)`: the transposed walks after `π` and `ℒ^{0,A}_□`, the scalar walks after `π` and `ℒ^{μ,A}_□`;
* `-𝒞P𝒮` after the last two groups.
The exponents add up to `-1` in each product, the rates halve with each product (`δ → δ/32`), and the constant is
`vwiiC` (with `‖c₃‖, ‖c₄‖ ≤ 1`). In the application `c₃ = a₀`, `c₄ = a₀²` match the units of the scalar and the
transposed walks with those of `G' = G_aπ`.
* `divKind_act_smul`, `vwiiC`, `vw_ii_products`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

omit [NeZero N] in
lemma divKind_act_smul (β : ℝ) (u : Fine → GLN) (c : ℂ) (s : E3) :
    (divKind (N := N) (S := S) β).act u (c • s) = c • (divKind (N := N) (S := S) β).act u s := by
  refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
    (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_))
  · change Ad (u x) (c • s.1 μ ν x) = c • Ad (u x) (s.1 μ ν x); rw [Ad_smul]
  · change Ad (u x) (c • s.2.1 x) = c • Ad (u x) (s.2.1 x); rw [Ad_smul]
  · change Ad (u x) (c • s.2.2 μ x) = c • Ad (u x) (s.2.2 μ x); rw [Ad_smul]

/-- A scalar multiple of a family into sources in divergence form, `‖c‖ ≤ 1`. -/
lemma FamX.smul_div {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (N := N) (S := S) E₁}
    {β B : ℝ} (hB : 0 ≤ B) {p : ℤ} {δ : ℝ} {P : Quad S N → Prop} {A : Quad S N → E₁ →L[ℂ] E3}
    (h : FamX hD RW G 𝔔 κ₁ (divKind β) B p δ P A) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    FamX hD RW G 𝔔 κ₁ (divKind β) B p δ P (fun Φ => (c • ContinuousLinearMap.id ℂ E3).comp (A Φ)) := by
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  refine (h.compL (c • ContinuousLinearMap.id ℂ E3) (norm_nonneg c) (fun U g y => ?_) dk.nonneg
    (fun u _ g => ?_)).mono_B (mul_le_of_le_one_left hB hc)
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, dk.smul]
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, divKind_act_smul]

/-- **The constant of the family of `lem:vertex-walks`(ii)**, from the constants `B_x` of the walk families and
`B_y` of the terms of one cube. -/
def vwiiC (S : SeqDom) (RW : ℕ) (N : ℕ) (δ Bx By : ℝ) : ℝ :=
  let c := fun d : ℝ => (S.toContSeq).c1 (1 / 4) d * countN2 S.L RW
  let L : ℝ := S.L
  let sN := Real.sqrt N
  let g1 := c δ * L * By * Bx
  let g2a := c (δ / 2) * L ^ 2 * Bx * (sN * (c δ * L * By * Bx))
  let g2b := c (δ / 2) * L * Bx * (sN * (c δ * L * By * Bx))
  let g2c := c (δ / 2) * L * Bx * (c δ * L * By * Bx)
  let g3a := c δ * L ^ 2 * Bx * (sN * By)
  let g3b := c δ * L * Bx * (sN * By)
  let g23 := (g2a + 4 * g2b + g2c) + (g3a + 4 * g3b)
  let g4 := c (δ / 16) * L * Bx * (c (δ / 8) * Bx * (c (δ / 4) * L * Bx * g23))
  g1 + (g23 + g4)

variable {G : GaugeGroup N} (hG : G.LieInput) in
/-- **The operator expanded by the family of `lem:vertex-walks`(ii)**, from the operators of the factors. -/
def vwiiOp (c3 c4 : ℂ) (Λ : F1 →L[ℂ] F0) (Mo No : F0 →L[ℂ] E3) (L0L : F0 →L[ℂ] F0)
    (LmuL : Fin 4 → F0 →L[ℂ] F0) (L0A : F1 →L[ℂ] F0) (LmuA : Fin 4 → F1 →L[ℂ] F0) (T2 : F0 →L[ℂ] E3)
    (T3 : Fin 4 → F0 →L[ℂ] E3) (T4 : E3 →L[ℂ] E3) (Po : F0 →L[ℂ] F0) (Co : F0 →L[ℂ] E3) (Sd : E3 →L[ℂ] F0) :
    F1 →L[ℂ] E3 :=
  let lam' := (ContinuousLinearMap.id ℂ F0).comp Λ
  let g2b := fun μ : Fin 4 => ((c3 • ContinuousLinearMap.id ℂ E3).comp (T3 μ)).comp ((piL hG S).comp ((LmuL μ).comp Λ))
  let g3b := fun μ : Fin 4 => ((c3 • ContinuousLinearMap.id ℂ E3).comp (T3 μ)).comp ((piL hG S).comp (LmuA μ))
  let g23 := ((T2.comp ((piL hG S).comp (L0L.comp Λ)) + (g2b 0 + (g2b 1 + (g2b 2 + g2b 3)))) +
      ((c4 • ContinuousLinearMap.id ℂ E3).comp T4).comp (No.comp lam')) +
    (T2.comp ((piL hG S).comp L0A) + (g3b 0 + (g3b 1 + (g3b 2 + g3b 3))))
  Mo.comp lam' + (g23 + (-ContinuousLinearMap.id ℂ E3).comp (Co.comp (Po.comp (Sd.comp g23))))

/-- **The family of `lem:vertex-walks`(ii)** from the families of the factors with their expansions. -/
theorem vw_ii_products {G : GaugeGroup N} (hG : G.LieInput) (β : ℝ) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 4 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) {Bx By : ℝ} (hBx : 0 ≤ Bx)
    {c3 c4 : ℂ} (hc3 : ‖c3‖ ≤ 1) (hc4 : ‖c4‖ ≤ 1)
    {Λ : Quad S N → F1 →L[ℂ] F0} {Mo No : Quad S N → F0 →L[ℂ] E3} {L0L : Quad S N → F0 →L[ℂ] F0}
    {LmuL : Fin 4 → Quad S N → F0 →L[ℂ] F0} {L0A : Quad S N → F1 →L[ℂ] F0} {LmuA : Fin 4 → Quad S N → F1 →L[ℂ] F0}
    {T2 : Quad S N → F0 →L[ℂ] E3} {T3 : Fin 4 → Quad S N → F0 →L[ℂ] E3} {T4 : Quad S N → E3 →L[ℂ] E3}
    {Po : Quad S N → F0 →L[ℂ] F0} {Co : Quad S N → F0 →L[ℂ] E3} {Sd : Quad S N → E3 →L[ℂ] F0}
    (hΛ : FamX hD RW G 𝔔 (fieldKind1 β) (fieldLapKind β) Bx 1 δ P Λ)
    (hMo : FamX hD RW G 𝔔 (fieldKind β) (divKind β) By (-2) δ P Mo)
    (hNo : FamX hD RW G 𝔔 (fieldKind β) (divKind β) By (-2) δ P No)
    (hL0L : FamX hD RW G 𝔔 (fieldLapKind β) sourceKind By (-3) δ P L0L)
    (hLmuL : ∀ μ, FamX hD RW G 𝔔 (fieldLapKind β) sourceKind By (-2) δ P (LmuL μ))
    (hL0A : FamX hD RW G 𝔔 (fieldKind1 β) sourceKind By (-2) δ P L0A)
    (hLmuA : ∀ μ, FamX hD RW G 𝔔 (fieldKind1 β) sourceKind By (-1) δ P (LmuA μ))
    (hT2 : FamX hD RW G 𝔔 sourceKind (divKind β) Bx 1 δ P T2)
    (hT3 : ∀ μ, FamX hD RW G 𝔔 sourceKind (divKind β) Bx 0 δ P (T3 μ))
    (hT4 : FamX hD RW G 𝔔 (divKind β) (divKind β) Bx 0 δ P T4)
    (hPo : FamX hD RW G 𝔔 sourceKind (fieldKind β) Bx (-1) δ P Po)
    (hCo : FamX hD RW G 𝔔 (fieldKind β) (divKind β) Bx 0 δ P Co)
    (hSd : FamX hD RW G 𝔔 (divKind β) sourceKind Bx 1 δ P Sd) :
    FamX hD RW G 𝔔 (fieldKind1 β) (divKind β) (vwiiC S RW N δ Bx By) (-1) (δ / 32) P
      (fun Φ => vwiiOp hG c3 c4 (Λ Φ) (Mo Φ) (No Φ) (L0L Φ) (fun μ => LmuL μ Φ) (L0A Φ) (fun μ => LmuA μ Φ)
        (T2 Φ) (fun μ => T3 μ Φ) (T4 Φ) (Po Φ) (Co Φ) (Sd Φ)) := by
  have sk := sourceKind_isBlockNorm (N := N) (S := S)
  have fk := fieldKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have flk := fieldLapKind_isBlockNorm (N := N) (S := S) β
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  obtain ⟨r0, l0⟩ := hr 0 (by norm_num)
  obtain ⟨r1, l1⟩ := hr 1 (by norm_num)
  obtain ⟨r2, l2⟩ := hr 2 (by norm_num)
  obtain ⟨r3, l3⟩ := hr 3 (by norm_num)
  obtain ⟨r4, l4⟩ := hr 4 (by norm_num)
  rw [pow_zero, div_one] at r0 l0
  rw [pow_one] at r1 l1
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at r2 l2
  rw [show (2 : ℝ) ^ 3 = 8 by norm_num] at r3 l3
  rw [show (2 : ℝ) ^ 4 = 16 by norm_num] at r4 l4
  have hδ2 : 0 < δ / 2 := by positivity
  have hδ4 : 0 < δ / 4 := by positivity
  have hδ8 : 0 < δ / 8 := by positivity
  have hδ16 : 0 < δ / 16 := by positivity
  -- the field of `λ` read as a field
  have hlam := hΛ.compL (ContinuousLinearMap.id ℂ F0) zero_le_one
    (fun U g y => by rw [one_mul]; exact lapField_le U β g y) fk.nonneg (fun u _ g => rfl)
  have hlam' := hlam.congr (one_mul Bx) rfl rfl (fun _ _ => rfl)
  -- `π` on sources
  have piC := fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : ObjKind (N := N) (S := S) E} {B : ℝ}
      {p : ℤ} {d : ℝ} {A : Quad S N → E →L[ℂ] F0} (h : FamX hD RW G 𝔔 κ sourceKind B p d P A) =>
    h.compL (piL hG S) (Real.sqrt_nonneg N) (pi_blk hG) sk.nonneg (pi_act hG)
  -- (1) `𝓜_□λ`
  have g1 := (hMo.prod hsep hlam' fk1 fk dk hδ r0 (hp_le (by norm_num) l0) hP).congr rfl
    (show (-2 : ℤ) + 1 = -1 by norm_num) rfl (fun _ _ => rfl)
  -- (2a) `G'^T π ℒ^{0,λ} λ`
  have x2a := (hL0L.prod hsep hΛ fk1 flk sk hδ r0 (hp_le (by norm_num) l0) hP).congr rfl
    (show (-3 : ℤ) + 1 = -2 by norm_num) rfl (fun _ _ => rfl)
  have g2a := ((hT2.mono_rate sk.nonneg (by linarith : δ / 2 ≤ δ)).prod hsep (piC x2a) fk1 sk dk hδ2 r1
    (hp_le (by norm_num) l1) hP).congr rfl (show (1 : ℤ) + -2 = -1 by norm_num) (show δ / 2 / 2 = δ / 4 by ring)
    (fun _ _ => rfl)
  -- (2b) `a₀ G'^T D^*_μ π ℒ^{μ,λ} λ`
  have g2b := fun μ : Fin 4 =>
    ((((hT3 μ).smul_div hBx hc3).mono_rate sk.nonneg (by linarith : δ / 2 ≤ δ)).prod hsep
      (piC (((hLmuL μ).prod hsep hΛ fk1 flk sk hδ r0 (hp_le (by norm_num) l0) hP).congr rfl
        (show (-2 : ℤ) + 1 = -1 by norm_num) rfl (fun _ _ => rfl))) fk1 sk dk hδ2 r1 (hp_le (by norm_num) l1)
        hP).congr rfl (show (0 : ℤ) + -1 = -1 by norm_num) (show δ / 2 / 2 = δ / 4 by ring) (fun _ _ => rfl)
  -- (2c) `a₀² G'^T Δ 𝒩 λ`
  have y2c := (hNo.prod hsep hlam' fk1 fk dk hδ r0 (hp_le (by norm_num) l0) hP).congr rfl
    (show (-2 : ℤ) + 1 = -1 by norm_num) rfl (fun _ _ => rfl)
  have g2c := (((hT4.smul_div hBx hc4).mono_rate dk.nonneg (by linarith : δ / 2 ≤ δ)).prod hsep y2c fk1 dk dk hδ2
    r1 (hp_le (by norm_num) l1) hP).congr rfl (show (0 : ℤ) + -1 = -1 by norm_num) (show δ / 2 / 2 = δ / 4 by ring)
    (fun _ _ => rfl)
  -- (3) `G'^T π ℒ^{0,A} A`, `a₀ G'^T D^*_μ π ℒ^{μ,A} A`
  have g3a := ((hT2.prod hsep (piC hL0A) fk1 sk dk hδ r0 (hp_le (by norm_num) l0) hP).congr rfl
    (show (1 : ℤ) + -2 = -1 by norm_num) rfl (fun _ _ => rfl)).mono_rate fk1.nonneg (by linarith : δ / 4 ≤ δ / 2)
  have g3b := fun μ : Fin 4 =>
    ((((hT3 μ).smul_div hBx hc3).prod hsep (piC (hLmuA μ)) fk1 sk dk hδ r0 (hp_le (by norm_num) l0) hP).congr
      rfl (show (0 : ℤ) + -1 = -1 by norm_num) rfl (fun _ _ => rfl)).mono_rate fk1.nonneg
      (by linarith : δ / 4 ≤ δ / 2)
  have g23 := ((g2a.add ((g2b 0).add ((g2b 1).add ((g2b 2).add (g2b 3))))).add g2c).add
    (g3a.add ((g3b 0).add ((g3b 1).add ((g3b 2).add (g3b 3)))))
  -- (4) `-𝒞P𝒮` after the second and third groups
  have s4 := ((hSd.mono_rate dk.nonneg (by linarith : δ / 4 ≤ δ)).prod hsep g23 fk1 dk sk hδ4 r2
    (hp_le (by norm_num) l2) hP).congr rfl (show (1 : ℤ) + -1 = 0 by norm_num) (show δ / 4 / 2 = δ / 8 by ring)
    (fun _ _ => rfl)
  have p4 := ((hPo.mono_rate sk.nonneg (by linarith : δ / 8 ≤ δ)).prod hsep s4 fk1 sk fk hδ8 r3
    (hp_le (by norm_num) l3) hP).congr rfl (show (-1 : ℤ) + 0 = -1 by norm_num) (show δ / 8 / 2 = δ / 16 by ring)
    (fun _ _ => rfl)
  have c4' := ((hCo.mono_rate fk.nonneg (by linarith : δ / 16 ≤ δ)).prod hsep p4 fk1 fk dk hδ16 r4
    (hp_le (by norm_num) l4) hP).congr rfl (show (0 : ℤ) + -1 = -1 by norm_num) (show δ / 16 / 2 = δ / 32 by ring)
    (fun _ _ => rfl)
  have g4 := c4'.compL (-ContinuousLinearMap.id ℂ E3) zero_le_one
    (fun U g y => by
      rw [show (-ContinuousLinearMap.id ℂ E3) g = (-1 : ℂ) • g by simp, dk.smul]; simp)
    dk.nonneg (fun u _ g => by
      rw [show ∀ s : E3, (-ContinuousLinearMap.id ℂ E3) s = (-1 : ℂ) • s from fun s => by simp,
        show ∀ s : E3, (-ContinuousLinearMap.id ℂ E3) s = (-1 : ℂ) • s from fun s => by simp,
        divKind_act_smul])
  have tot := (g1.mono_rate fk1.nonneg (by linarith : δ / 32 ≤ δ / 2)).add
    ((g23.mono_rate fk1.nonneg (by linarith : δ / 32 ≤ δ / 4)).add g4)
  refine tot.congr ?_ rfl rfl (fun _ _ => rfl)
  simp only [vwiiC, Int.natAbs_one, Int.natAbs_neg, Int.natAbs_zero, pow_one, pow_zero]
  norm_num
  ring

end WalkFamilies
end CoreLean

end
