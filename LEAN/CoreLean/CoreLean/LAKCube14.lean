module

public import CoreLean.LAScaleSmall
public import CoreLean.LAKCube9
public import CoreLean.LAKCube11

@[expose] public section

/-! # `𝖪_{□'} = 𝖪_□` for a cube of the fourth term and its image, at a small field

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind: the per-cube identity
`𝖪'_{□'}(𝔥', Θ', 𝓗') = 𝖪_□(𝔥, Θ, 𝓗)` for a cube `□ ∈ 𝒢_{n+1}` with `□̂₀ ⊂ Y` and its image, at the forms carried on `X̂`,
under the smallness of the field `𝓗` of the cube (`eq:cube-field`, `CubeFieldSmall`) and of its gauge
(`CubeGaugeSmall`; in the second setting only `Θ' ∈ G^c` and `𝔥' ∈ 𝔤^c` are used) (`KCube_cube_grid`).
* `CubeFieldSmall S n k U β η H`: `𝓗` has its values in `𝔤^c` and the bounds `FieldBounds` on `□^{∼4}` at the scale `n`
  (the conclusion of `crit_fieldBounds` at `H = fieldQ(…)(p)`).
* `CubeGaugeSmall S n k Θ 𝔥 γ₀`: `Θ ∈ G^c` and `‖Ad_Θ‖ ⩽ 3` at the fine sites of `□₀`, `𝔥` has its values in `𝔤^c`, and
  `a_n sup_{□^{∼4}}‖𝔥‖ ⩽ γ₀` (from `cube_terms_setting` and the bounds of the gauge of the cube, as in
  `cube_terms_v_box`).
* `cubeAp_small`: `𝐀' = cubeAp(Θ, 𝓗)` has its values in `𝔤^c` and `a_j‖𝐀'‖ ⩽ 3(a_j/a_n)η`, as in `cube_fields`.
* The bounds on the bonds of the box `Z_τ ⊂ □^{∼4}` (`InKCube.level`) of a contributing term of the scale `j` are
  `α_j = 3(a_j/a_n)η` and `γ_j = (a_j/a_n)γ₀`, so `α_j + γ_j ⩽ 3(η + γ₀)`, and the chart bounds of `cubeBox_grid` follow from
  `C(η + γ₀) ⩽ 1` and `C(η + γ₀) ⩽ min{α₀, α₁}` with `C = 3/c₀ + 3K₀/c₂₀ + 6K₀/(C_dε_cube) + 1`
  (`C_dε_cube = C_d a^v_1'/C_d'` of the numbers `P₀`).
* `CubeFieldSmall`, `CubeGaugeSmall`, `cubeAp_small`, `cubeAp_lieC`, `KCube_cube_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The field of a cube is small** (`eq:cube-field`): values in `𝔤^c` and `FieldBounds` on `□^{∼4}` at the scale
`n`. -/
def CubeFieldSmall (Gg : GaugeGroup N) (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : Config N (SequenceAverages.N0 S)) (β η : ℝ) (H : Form1 N (SequenceAverages.N0 S)) : Prop :=
  (∀ μ x, H μ x ∈ Gg.lieC) ∧ FieldBounds S (cube4 S n k) n U β η H

/-- **The gauge of a cube is small**: `Θ ∈ G^c`, `‖Ad_Θ‖ ⩽ 3` at the fine sites of `□₀`, `𝔥` with values in `𝔤^c` and
`a_n sup_{□^{∼4}}‖𝔥‖ ⩽ γ₀`. -/
def CubeGaugeSmall (Gg : GaugeGroup N) (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (Θ : Site (SequenceAverages.N0 S) → Matˣ) (h : Form1 N (SequenceAverages.N0 S)) (γ₀ : ℝ) : Prop :=
  (∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ Gg.complexified) ∧
    (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) ∧
    (∀ μ x, h μ x ∈ Gg.lieC) ∧ sp S.L S.k n * sup1On S (cube4 S n k) h ≤ γ₀

/-- **The field `𝐀' = cubeAp(Θ, 𝓗)`**: values in `𝔤^c`, and `a_j‖𝐀'‖ ⩽ 3(a_j/a_n)η` (as in `cube_fields`). -/
theorem cubeAp_small {Gg : GaugeGroup N} (hG : Gg.LieInput) (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {Θ : Site (SequenceAverages.N0 S) → Matˣ}
    (hΘC : ∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ Gg.complexified)
    (hΘK : ∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖)
    {H : Form1 N (SequenceAverages.N0 S)} (hHl : ∀ μ x, H μ x ∈ Gg.lieC) {η : ℝ}
    (hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η) (j : ℕ) :
    (∀ μ x, cubeAp S n k Θ H μ x ∈ Gg.lieC) ∧
      ∀ μ x, sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖ ≤ 3 * (sp S.L S.k j / sp S.L S.k n) * η := by
  have hsub := cube4_sub_cube0 S hnk k
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hS1 : 0 ≤ sup1On S (cube4 S n k) H := supOn_nonneg fun _ => norm_nonneg _
  have hη : 0 ≤ η := (mul_nonneg hspn.le hS1).trans hHs
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k n := (div_pos hspj hspn).le
  refine ⟨fun μ x => ?_, fun μ x => ?_⟩
  · unfold cubeAp
    split_ifs with hx
    · exact GaugeGroup.Ad_mem_lieC hG (hΘC x (hsub hx.1)) (hHl μ x)
    · exact (Gg.lieCSubmodule hG).zero_mem
  · unfold cubeAp
    split_ifs with hx
    · have h1 : ‖H μ x‖ ≤ sup1On S (cube4 S n k) H :=
        le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
          (f := fun q => ‖H q.1 q.2‖) (a := (μ, x)) hx
      have h2 : sp S.L S.k n * ‖H μ x‖ ≤ η := (mul_le_mul_of_nonneg_left h1 hspn.le).trans hHs
      have h3 : sp S.L S.k j * ‖H μ x‖ ≤ sp S.L S.k j / sp S.L S.k n * η := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hspn]
        have := mul_le_mul_of_nonneg_left h2 hspj.le
        linarith only [this]
      have h4 := hΘK x (hsub hx.1) (H μ x)
      have h5 := mul_le_mul_of_nonneg_left h4 hspj.le
      linarith only [h3, h5]
    · rw [norm_zero, mul_zero]
      positivity

/-- **`𝐀' = cubeAp(Θ, 𝓗)` has its values in `𝔤^c`** if `Θ ∈ G^c` at the fine sites of `□₀` and `𝓗` has its values in
`𝔤^c`. -/
theorem cubeAp_lieC {Gg : GaugeGroup N} (hG : Gg.LieInput) (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {Θ : Site (SequenceAverages.N0 S) → Matˣ}
    (hΘC : ∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ Gg.complexified)
    {H : Form1 N (SequenceAverages.N0 S)} (hHl : ∀ μ x, H μ x ∈ Gg.lieC) :
    ∀ μ x, cubeAp S n k Θ H μ x ∈ Gg.lieC := fun μ x => by
  unfold cubeAp
  split_ifs with hx
  · exact GaugeGroup.Ad_mem_lieC hG (hΘC x (cube4_sub_cube0 S hnk k hx.1)) (hHl μ x)
  · exact (Gg.lieCSubmodule hG).zero_mem

namespace WGrid

/-- **`𝖪'_{□'}(𝔥', Θ', 𝓗') = 𝖪_□(𝔥, Θ, 𝓗)` for a cube of the fourth term and its image, at a small field** (see the module
documentation). -/
theorem KCube_cube_grid {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct : ℝ, 0 < a ∧ 0 < Cct ∧
    ∀ (G : WGrid) [G.DirFixed] (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
      (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
      (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
      (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
      (hR27 : 27 ≤ G.S.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hL15 : 15 ≤ G.S.L)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT)
      (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
      {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      (hreg : ∀ j, 1 ≤ j → j ≤ G.n → ∃ (E₀ κ : ℝ) (T : OldFamily (S := G.S) Q j α₀ α₁ E₀ κ)
        (T' : OldFamily (S := G.S') (Q.transport G.S' G.hL hmM hmcS) j α₀ α₁ E₀ κ), E j = T.E ∧ E' j = T'.E ∧ ∀ X, T.dom.set X ⊆ 𝒟 j X)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k),
        ZoneChart G.S' (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) τ.scale hj)
      {β β' : ℕ → ℝ} (hβ : ∀ j, β' j = β j)
      (h : Form1 N (SequenceAverages.N0 G.S)) (Θ : Site (SequenceAverages.N0 G.S) → Matˣ)
      (H : Form1 N (SequenceAverages.N0 G.S)) (h' : Form1 N (SequenceAverages.N0 G.S'))
      (Θ' : Site (SequenceAverages.N0 G.S') → Matˣ) (H' : Form1 N (SequenceAverages.N0 G.S'))
      (hcar : ∀ μ (x : Site (SequenceAverages.N0 G.T)), x ∈ G.X → x + CoreLean.unit _ μ ∈ G.X →
        h' μ (G.τ.map x) = h μ x ∧
        cubeAp G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) Θ' H' μ (G.τ.map x) = cubeAp G.S G.n k Θ H μ x ∧
        cubeFieldA G.S' Θ' (zetaSite (S := G.S') (n := G.n)
            (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩)) H' μ (G.τ.map x) =
          cubeFieldA G.S Θ (zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩)) H μ x)
      {U : Config N (SequenceAverages.N0 G.S)} {βd η γ₀ : ℝ}
      (hFS : CubeFieldSmall Gg G.S G.n k U βd η H) (hGS : CubeGaugeSmall Gg G.S G.n k Θ h γ₀)
      (hΘC' : ∀ x ∈ fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)), Θ' x ∈ Gg.complexified)
      (hhl' : ∀ μ x, h' μ x ∈ Gg.lieC) (hHl' : ∀ μ x, H' μ x ∈ Gg.lieC)
      (hη : 0 < η) (hC1 : Cct * (η + γ₀) ≤ 1) (hC2 : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min α₀ α₁),
      KCube (Q.transport G.S' G.hL hmM hmcS) OD' E' β' (Fin.last G.n)
          ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ' h' Θ' H' =
        KCube Q OD E β (Fin.last G.n) ⟨k, hk⟩ cZ h Θ H := by
  obtain ⟨a, c₂₀, c₀, K₀, ha, hc₂₀, hc₀, hK₀, hB⟩ := cubeBox_grid (hG := hG) hGc hconn R₀ P₀ hP₀
  set ε₀ : ℝ := P₀.C_d * (P₀.aV1' / P₀.C_d') with hε₀def
  have hε₀ : 0 < ε₀ := by
    have := P₀.one_le_C_d; have := P₀.C_d'_pos; have := P₀.aV1'_pos
    rw [hε₀def]; positivity
  refine ⟨a, 3 / c₀ + 3 * K₀ / c₂₀ + 6 * K₀ / ε₀ + 1, ha, by positivity, ?_⟩
  intro G _ hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s Y hR k hk hsub hkX hk' OD OD' hNt hR27 hΩ2 hL15 Q hmcS
    hSL hSame hϱ hM hβd α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' β β' hβ h Θ H h' Θ' H' hcar U βd η γ₀ hFS hGS
    hΘC' hhl' hHl' hη hC1 hC2
  set Cct := 3 / c₀ + 3 * K₀ / c₂₀ + 6 * K₀ / ε₀ + 1 with hCctdef
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hspn := Lattices.sp_pos (k := G.S.k) G.S.Lpos G.n
  obtain ⟨hΘC, hΘK, hhl, hhs⟩ := hGS
  have hγ₀ : 0 ≤ γ₀ := (mul_nonneg hspn.le (supOn_nonneg fun _ => norm_nonneg _)).trans hhs
  -- the smallness
  set w := η + γ₀ with hwdef
  have hw0 : 0 ≤ w := by linarith only [hη, hγ₀]
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have t1 : 0 ≤ 3 / c₀ := by positivity
  have t2 : 0 ≤ 3 * K₀ / c₂₀ := by positivity
  have t3 : 0 ≤ 6 * K₀ / ε₀ := by positivity
  have h3w : 3 * w ≤ c₀ := by
    have h := (mul_le_mul_of_nonneg_right (show 3 / c₀ ≤ Cct by rw [hCctdef]; linarith only [t2, t3]) hw0).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc₀] at h
    exact h
  have hKw : 3 * K₀ / c₂₀ * w ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 3 * K₀ / c₂₀ ≤ Cct by rw [hCctdef]; linarith only [t1, t3]) hw0).trans hC1
  have hKε : 6 * K₀ * w ≤ ε₀ := by
    have h := (mul_le_mul_of_nonneg_right (show 6 * K₀ / ε₀ ≤ Cct by rw [hCctdef]; linarith only [t1, t2]) hw0).trans
      hC1
    rw [div_mul_eq_mul_div, div_le_one hε₀] at h
    exact h
  have hCdQ : Q.P.C_d * cubeEps G.S Q = ε₀ := by
    have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
    have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
    have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
    rw [hε₀def]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  -- the forms of the second setting have their values in `𝔤^c`
  have hAl' := cubeAp_lieC hG G.S' hmk' (imgIdx hmM hvd hdN hdN' k hkX) hΘC' hHl'
  refine KCube_grid hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt Q
    (Q.transport G.S' G.hL hmM hmcS) E E' hβ cZ cZ' h Θ H h' Θ' H' fun τ hτ hτ' => ?_
  obtain ⟨hj1, hjn, -⟩ := scale_facts OD hτ.1
  have hspj := Lattices.sp_pos (k := G.S.k) G.S.Lpos τ.scale
  set r := sp G.S.L G.S.k τ.scale / sp G.S.L G.S.k G.n with hrdef
  have hr0 : 0 < r := div_pos hspj hspn
  have hr1 : r ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono G.S hjn)
  obtain ⟨hAl, hAb⟩ := cubeAp_small hG G.S hmk k hΘC hΘK hFS.1 hFS.2.sup τ.scale
  -- the box lies in `□^{∼4}`
  obtain ⟨hl1, -, hl3, h4⟩ := InKCube.level G.hjk hR27 hΩ2 hL15 hτ
  have hjN : τ.scale + OD.Nt ≤ G.n := by
    have h5 : ((Fin.last G.n : Fin (G.n + 1)) : ℕ) = G.n := rfl
    rw [h5] at hl3
    omega
  have hKr : K₀ * (3 * r * η + r * γ₀) ≤ c₂₀ * min α₀ α₁ := by
    have h5 := box_scale_small G.S hjN hm0 hC2 hKw
    have h6 : K₀ * (3 * r * w) ≤ c₂₀ * min α₀ α₁ := by
      have h7 := mul_le_mul_of_nonneg_left h5 hc₂₀.le
      have h8 : c₂₀ * (3 * K₀ / c₂₀ * r * w) = K₀ * (3 * r * w) := by field_simp
      rwa [← hrdef, h8] at h7
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hK₀) h6
    have h9 := mul_nonneg hr0.le hγ₀
    rw [hwdef]
    linarith only [h9]
  have hhb : ∀ μ x, x ∈ bondsOf (fineSet G.S (box G.S G.n τ)) μ →
      sp G.S.L G.S.k τ.scale * ‖h μ x‖ ≤ r * γ₀ := fun μ x hx => by
    have h1 : ‖h μ x‖ ≤ sup1On G.S (cube4 G.S G.n k) h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 G.S) =>
          q.2 ∈ bondsOf (fineSet G.S (cube4 G.S G.n k)) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) ⟨h4 hx.1, h4 hx.2⟩
    have h2 : sp G.S.L G.S.k G.n * ‖h μ x‖ ≤ γ₀ := (mul_le_mul_of_nonneg_left h1 hspn.le).trans hhs
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    have := mul_le_mul_of_nonneg_left h2 hspj.le
    linarith only [this]
  -- the sizes `α + γ ⩽ 3(η + γ₀)`
  have hα : 0 < 3 * r * η := by positivity
  have hs3 : 3 * r * η + r * γ₀ ≤ 3 * w := by
    have e1 : 3 * r * η ≤ 3 * η := by
      have := mul_le_mul_of_nonneg_right hr1 hη.le
      linarith only [this]
    have e2 : r * γ₀ ≤ γ₀ := mul_le_of_le_one_left hγ₀ hr1
    rw [hwdef]; linarith only [e1, e2, hγ₀]
  have hKs : K₀ * (3 * r * η + r * γ₀) ≤ K₀ * (3 * w) := mul_le_mul_of_nonneg_left hs3 hK₀
  exact hB G hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt Q hmcS hSL hSame hϱ
    hM hβd hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' τ hτ hτ.2.2.1 hτ'.2.2.1 h _ _ h' _ _ (fun μ x hx hx' => hcar μ x hx hx')
    hAl hhl hAl' hhl' (mul_nonneg hr0.le hγ₀) hα (by linarith only [hs3, h3w]) (fun μ x _ => hAb μ x) hhb
    (by linarith only [hKr, mul_pos hc₂₀ hm0]) (by rw [hCdQ]; linarith only [hKs, hKε, hε₀])

end WGrid

end GridMaps
end CoreLean
