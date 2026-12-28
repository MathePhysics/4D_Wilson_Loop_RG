module

public import CoreLean.LAKCube10
public import CoreLean.LAKCube13

@[expose] public section

/-! # The numbers `𝖼^Z` of a contributing term of `𝖪_□` and of its image agree

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind: `boxInt_map_full_triple` and
`boxInt_map_full_pair` at the box `Z = Z_τ` of a contributing term `τ` of `𝖪_□` and the box `Z' = Z_{τ'}` of its image,
with every geometric hypothesis proved (`cubeBox_grid`), through `boxInt_map_full_tripleN`, `boxInt_map_full_pairN`.
* The boxes: the fine sites, the minimal and the inner domains correspond (`box_sites`, `box_minimal`, `box_inner`); they
  are unions of cubes of `π_{j−1}` (`box_cubes`) at the distance `Ma_j/2` from the set of the term (`box_far_triple`,
  `box_far_pair`, so `n_d = j`).
* The term: the fine sites of `X`, resp. of `X'_z`, lie in `X̂` with their boxes of the radius `12P` (`triple_deep`,
  `pair_deep`, from `triple_facts`, `pair_facts`, since the set of a contributing term lies in `□₀`).
* The sizes: the radius `R = 4L^{n+2}` of the cube of the step serves for the boxes (`cubeR_*`, `cube_h*`), since
  `j ≤ n`.
The hypotheses which remain are those of the statement: the grid map and the region, the setting of the pairs with its
constants, the regular families of the scales `j ≤ n` in both settings and the correspondence `hE` of their terms, the
charts of the boxes, the forms carried on `X̂` with values in `𝔤^c`, their bounds on the bonds of the box, and the chart
bounds `K₀(α + γ) < 2c₂₀min{α₀, α₁}`, `K₀(α + γ) < C_dε_cube`. The divisibility form `boxInt_map_full_*N` is used,
with `n' = m_M + n − m₁ − 1` (`cube_hvd`).
* `triple_deep`, `pair_deep`, `cubeBox_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

section Deep

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)

include hmM hvd hdN hdN' h10 h10' hab hab' hR hsub hNt in
/-- **The fine sites of the domain of a contributing term of the first kind correspond, and lie in `X̂` with their boxes
of the radius `12P`.** -/
theorem triple_deep {j : ℕ} {X : Set (Tor (ellT G.T.L G.T.mT))} {z : Tor (ellT G.T.L G.T.mT)}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ (OldTerm.triple (S := G.S) j X z)) :
    G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X) ∧
      ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
        ofs x w ∈ G.X := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hs := stepSide_pos G.S G.n
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hset0 : X ⊆ cube0 G.S G.n k := fun x hx =>
    near_cube0 G.S hmk k ((set_near_corner G.S OD k hk hτ x hx).trans (by linarith only [hs]))
  have hhat := (hatCells_mono G.S G.n G.mw G.hmw G.hC hab hset0).trans hsub
  obtain ⟨-, -, hXX', hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hτ.1 hhat
  exact ⟨hXX', hdeep⟩

include hmM hvd hdN hdN' h10 h10' hab hab' hR hsub hNt in
/-- **The fine sites of the cube `X'_z` of a contributing action term lie in `X̂` with their boxes of the radius
`12P`.** -/
theorem pair_deep {j : ℕ} {z : Site (SequenceAverages.N0 G.T)}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ (OldTerm.pair (S := G.S) j z)) :
    ∀ x ∈ fineSet G.T (actCube G.S j z), ∀ w : Fin 4 → ℤ,
      (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hMem := hτ.1
  obtain ⟨hj1, hjn, -, -⟩ := hMem
  have hspj : sp G.S.L G.S.k j = ((G.S.L ^ j : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    have e := WalkFamilies.sp_eq_a0 (S := G.S) j
    push_cast at e ⊢
    exact e
  have hsp0 : 0 < sp G.S.L G.S.k j := by
    rw [hspj]; exact mul_pos (Nat.cast_pos.2 (pow_pos G.S.Lpos _)) ha0
  have hzc : G.S.ef z ∈ (OldTerm.pair (S := G.S) j z).set := by
    show G.S.ef z ∈ cell (2 * sp G.S.L G.S.k j) (G.S.ef z)
    exact mem_cell.2 (by rw [sub_self, norm_zero]; linarith only [hsp0])
  have hzS := set_near_corner G.S OD k hk hτ _ hzc
  have hLj : 2 * (G.S.L ^ j + 1) ≤ P := by
    have h1 := G.hMw
    have h2 : G.S.L ^ (G.S.mM + G.n) = G.S.L ^ G.S.mM * G.S.L ^ G.n := pow_add _ _ _
    have h3 : G.S.L ^ j ≤ G.S.L ^ G.n := Nat.pow_le_pow_right G.S.Lpos hjn
    have h4 : 1 ≤ G.S.L ^ j := Nat.one_le_pow _ _ G.S.Lpos
    have h5 : 80 ≤ G.S.L ^ G.S.mM := by have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos; omega
    have h6 : 80 * G.S.L ^ G.n ≤ G.S.L ^ G.S.mM * G.S.L ^ G.n := Nat.mul_le_mul_right _ h5
    rw [hP, h2]; omega
  -- the cube of the action lies in `□₀`
  have hact : actCube G.S j z ⊆ cube0 G.S G.n k := by
    rintro _ ⟨w, hw, rfl⟩
    refine near_cube0 G.S hmk k ?_
    have hdw : Blocks.dinf w z ≤ G.S.L ^ j + 1 := Finset.sup_le fun μ _ => hw μ
    have hsPS : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.S := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
    have ha0S := CoreLean.SequenceAverages.a0_pos G.S
    have h1 : ‖G.S.ef w - G.S.ef z‖ ≤ ((G.S.L ^ j + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S := by
      exact (le_of_eq (norm_ef_sub (S := G.S) w z)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hdw) ha0S.le)
    have h2 : ((G.S.L ^ j + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S ≤ stepSide G.S G.n / 2 := by
      rw [hsPS]
      have : (2 * ((G.S.L ^ j + 1 : ℕ) : ℝ)) ≤ (P : ℝ) := by exact_mod_cast hLj
      have h' := mul_le_mul_of_nonneg_right this ha0S.le
      linarith only [h']
    have e : G.S.ef w - kPt G.S G.n k = (G.S.ef w - G.S.ef z) + (G.S.ef z - kPt G.S G.n k) := by abel
    rw [e]
    have t := norm_add_le (G.S.ef w - G.S.ef z) (G.S.ef z - kPt G.S G.n k)
    linarith only [t, h1, h2, hzS]
  have hhat := (hatCells_mono G.S G.n G.mw G.hmw G.hC hab hact).trans hsub
  obtain ⟨-, -, -, hdeep⟩ := pair_facts hmM hvd hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hτ.1 hhat
  exact hdeep

end Deep

/-- **The numbers `𝖼^Z` of a contributing term of `𝖪_□` and of its image agree** (see the module documentation). -/
theorem cubeBox_grid {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₂₀ c₀ K₀ : ℝ, 0 < a ∧ 0 < c₂₀ ∧ 0 < c₀ ∧ 0 ≤ K₀ ∧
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
      (τ : OldTerm G.S) (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ) (hj : τ.scale ≤ G.S.k)
      (hj' : (G.termMap τ).scale ≤ G.S'.k)
      (h A δA : Form1 N (SequenceAverages.N0 G.S)) (h' A' δA' : Form1 N (SequenceAverages.N0 G.S'))
      (hhA : ∀ μ (x : Site (SequenceAverages.N0 G.T)), x ∈ G.X → x + CoreLean.unit _ μ ∈ G.X →
        h' μ (G.τ.map x) = h μ x ∧ A' μ (G.τ.map x) = A μ x ∧ δA' μ (G.τ.map x) = δA μ x)
      (hAl : ∀ μ x, A μ x ∈ Gg.lieC) (hhl : ∀ μ x, h μ x ∈ Gg.lieC)
      (hAl' : ∀ μ x, A' μ x ∈ Gg.lieC) (hhl' : ∀ μ x, h' μ x ∈ Gg.lieC)
      {α γ : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) (hαγ : α + γ ≤ c₀)
      (hAb : ∀ μ x, x ∈ bondsOf (fineSet G.S (box G.S G.n τ)) μ → sp G.S.L G.S.k τ.scale * ‖A μ x‖ ≤ α)
      (hhb : ∀ μ x, x ∈ bondsOf (fineSet G.S (box G.S G.n τ)) μ → sp G.S.L G.S.k τ.scale * ‖h μ x‖ ≤ γ)
      (hρ2 : K₀ * (α + γ) < 2 * c₂₀ * min α₀ α₁) (hρr : K₀ * (α + γ) < Q.P.C_d * cubeEps G.S Q),
      boxInt (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n (G.termMap τ)) hj'
          (boxFn E' (G.termMap τ) hj' (cZ' _ hj')) h' A' δA' =
        boxInt Q (box G.S G.n τ) hj (boxFn E τ hj (cZ τ hj)) h A δA := by
  obtain ⟨a₁, c₁, c₀₁, K₁, ha₁, hc₁, hc₀₁, hK₁, hT⟩ := boxInt_map_full_tripleN (hG := hG) hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, c₀₂, K₂, ha₂, hc₂, hc₀₂, hK₂, hPr⟩ := boxInt_map_full_pairN (hG := hG) hGc hconn R₀ P₀ hP₀
  refine ⟨min a₁ a₂, min c₁ c₂, min c₀₁ c₀₂, max K₁ K₂, lt_min ha₁ ha₂, lt_min hc₁ hc₂, lt_min hc₀₁ hc₀₂,
    le_max_of_le_left hK₁, ?_⟩
  intro G _ hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s Y hR k hk hsub hkX hk' OD OD' hNt Q hmcS hSL hSame
    hϱ hM hβd α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' τ hτ hj hj' h A δA h' A' δA' hhA hAl hhl hAl' hhl' α γ
    hγ hα hαγ hAb hhb hρ2 hρr
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ G.S.Lpos
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hτ' := (KCond_termMap hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ).1
  obtain ⟨hW, hWW, hdeepZ⟩ :=
    box_sites hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ
  obtain ⟨hΩ, hΩX⟩ :=
    box_minimal hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt Q hmcS hτ
  obtain ⟨hΩDX, hΩDD, hΩW⟩ :=
    box_inner hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt Q hmcS hτ hj hj'
  obtain ⟨hj1, hjn, -⟩ := scale_facts OD hτ.1
  -- the sizes
  have hLpos := G.S.Lpos
  have hPj : G.S.L ^ τ.scale ≤ G.S.L ^ (G.n + 1) := Nat.pow_le_pow_right hLpos (by omega)
  have hsm : 2 * G.S.L ^ τ.scale < SequenceAverages.N0 G.T := by have := cube_hsm (G := G) h10; omega
  have hsm' : 2 * G.S.L ^ τ.scale < SequenceAverages.N0 G.T' := by have := cube_hsm' (G := G) h10' hmM; omega
  have hmMj : τ.scale ≤ G.T.mM + G.n + 1 := by omega
  have hmn' : τ.scale ≤ Q.P.m₁ + (G.S.mM + G.n - Q.P.m₁ - 1) + 1 := by
    have := mc_add_two_le Q
    have := Q.m₁_le
    omega
  have hh : 2 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (box G.S G.n τ) τ.scale hj Q.mc_le) + 1 = G.S.L :=
    (SequenceAverages.L_eq _).symm
  have hRM : 2 * (zoneT G.S Q (box G.S G.n τ) τ.scale hj).L ≤ (zoneT G.S Q (box G.S G.n τ) τ.scale hj).R *
      (zoneT G.S Q (box G.S G.n τ) τ.scale hj).L ^ (zoneT G.S Q (box G.S G.n τ) τ.scale hj).mM := by
    have hmc1 := one_le_mc Q (one_le_R₂ Q P₀ hP₀ hSame)
    have hm₁ := Q.m₁_le
    have hL3 : 3 ≤ G.S.L := G.S.three_le_L
    show 2 * G.S.L ≤ 27 * G.S.L ^ (Q.mc - Q.P.m₁) * G.S.L ^ Q.P.m₁
    have e : 27 * G.S.L ^ (Q.mc - Q.P.m₁) * G.S.L ^ Q.P.m₁ = 27 * G.S.L ^ Q.mc := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁]
    rw [e]
    have := Nat.pow_le_pow_right (show 1 ≤ G.S.L by omega) hmc1
    rw [pow_one] at this
    omega
  have hR1 : 1 ≤ cubeR (SequenceAverages.hS G.T) G.n := by
    unfold cubeR
    have := Nat.one_le_pow (G.n + 2) (2 * SequenceAverages.hS G.T + 1) (by omega)
    omega
  have hRP : (cubeR (SequenceAverages.hS G.T) G.n : ℤ) ≤ 4 * (P : ℤ) := by
    have := cubeR_le_P (G := G)
    have : cubeR (SequenceAverages.hS G.T) G.n ≤ 4 * P := by omega
    exact_mod_cast this
  have hbox : ∀ y, G.T.ef y ∈ zoneΩ G.S Q (box G.S G.n τ) τ.scale hj → ∀ w : Fin 4 → ℤ,
      (∀ i, |w i| ≤ (cubeR (SequenceAverages.hS G.T) G.n : ℤ)) → ofs y w ∈ G.X :=
    fun y hy w hw => hdeepZ y (hΩW hy) w fun ν => (hw ν).trans hRP
  have hhA' : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' box G.S G.n τ) μ →
      h' μ (G.τ.map x) = h μ x ∧ A' μ (G.τ.map x) = A μ x ∧ δA' μ (G.τ.map x) = δA μ x :=
    fun μ x hx => hhA μ x (hW hx.1) (hW hx.2)
  have hZ := box_cubeUnion G.S hmk OD hτ.2.1
  have hZ' := box_cubeUnion G.S' hmk' OD' hτ'.2.1
  have hM6 : 6 ≤ G.S.L ^ G.S.mM := by
    have h1 := G.hMw
    have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos
    omega
  have hM6' : 6 ≤ G.S'.L ^ G.S'.mM := by rw [show G.S'.L = G.S.L from G.hL, hmM]; exact hM6
  -- the constants
  have hαγ0 : 0 ≤ α + γ := by linarith only [hα, hγ]
  have hm0 : 0 ≤ min α₀ α₁ := (lt_min hα₀ hα₁).le
  have hK1 : K₁ * (α + γ) ≤ max K₁ K₂ * (α + γ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hαγ0
  have hK2 : K₂ * (α + γ) ≤ max K₁ K₂ * (α + γ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hαγ0
  have hc1 : 2 * min c₁ c₂ * min α₀ α₁ ≤ 2 * c₁ * min α₀ α₁ :=
    mul_le_mul_of_nonneg_right (by linarith only [min_le_left c₁ c₂]) hm0
  have hc2 : 2 * min c₁ c₂ * min α₀ α₁ ≤ 2 * c₂ * min α₀ α₁ :=
    mul_le_mul_of_nonneg_right (by linarith only [min_le_right c₁ c₂]) hm0
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · -- a term `(j, X, z)`
    obtain ⟨E₀, κ, T, T', hET, hET', h𝒟⟩ := hreg j hj1 hjn
    obtain ⟨hXX', hdX⟩ := triple_deep hmM hvd hdN hdN' h10 h10' hab hab' hR k hk hsub OD OD' hNt hτ
    have hXX : fineSet G.T X ⊆ G.X := fun x hx => by
      have := hdX x hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
      rwa [GridMaps.ofs_zero] at this
    have hP1' : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP1
    have hX4 : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X := fun x hx w hw =>
      hdX x hx w fun ν => (hw ν).trans (by linarith only [hP1'])
    have hXY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X →
        G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y := fun x hx => by
      have hs := stepSide_pos G.S G.n
      have hset0 : X ⊆ cube0 G.S G.n k := fun y hy =>
        near_cube0 G.S hmk k ((set_near_corner G.S OD k hk hτ y hy).trans (by linarith only [hs]))
      have hhat := (hatCells_mono G.S G.n G.mw G.hmw G.hC hab hset0).trans hsub
      obtain ⟨c, hcY, -, hxc⟩ := site_cell_of_hat hab hhat hx
      exact Set.mem_iUnion₂.2 ⟨c, hcY, hxc⟩
    have hM1 : (OldTerm.triple (S := G.S) j X z).Mem OD := hτ.1
    have hM1' : (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)).Mem OD' := hτ'.1
    obtain ⟨-, -, hzZs, hXl, hzX, -⟩ := hM1
    obtain ⟨-, -, hzZs', hXl', hzX', -⟩ := hM1'
    exact hT G Q hj hj' hmM hmcS _ _ (cZ _ hj) (cZ' _ hj') hW hWW hΩ hΩX hmMj _ (cube_hvd Q hvd) hmn' hsm hsm'
      (fun i hi => cube_hrad h10 h10' hmM _ rfl i (by omega)) hRM hΩDX hΩDD hΩW
      (cubeR (SequenceAverages.hS G.T) G.n) hR1 hbox (cubeR_N h10) (cubeR_N' hmM h10')
      (fun i hi => cubeR_RR (G := G) i (by omega)) (fun i hi => cubeR_rad (G := G) i (by omega))
      (fun i hi => cubeR_b (G := G) hh i (by omega))
      (fun d => (cube_hRs h10 h10' hmM hh ((G.minSeq_scale_le hj Q.mc_le _ d).trans (by omega))).1)
      (fun d => (cube_hRs h10 h10' hmM hh ((G.minSeq_scale_le hj Q.mc_le _ d).trans (by omega))).2)
      (fun d i _ => cube_hNbig h10 hh _ i)
      (fun d i _ => cube_hNbig' h10' hmM hh ((SequenceAverages.L_eq _).symm.trans G.hL) _ i)
      hSL hSame hϱ hM hβd hj hj' hj1 le_rfl hZ hZ' hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) T T' E E' hET hET' hXl hXl'
      (box_far_triple G.S hmk OD hτ.1 hτ.2.1) (box_far_triple G.S' hmk' OD' hτ'.1 hτ'.2.1) z (G.cellMap z)
      ⟨(OD.Zs_sub j hzZs).1, hzX⟩ ⟨(OD'.Zs_sub j hzZs').1, hzX'⟩ hXX hXX' (fun p hp => hE j X z hτ.1 hXY hXX hXX' p (h𝒟 X hp)) hX4 h A δA h' A' δA'
      hhA' hAl hhl hAl' hhl' hγ hα (hαγ.trans (min_le_left _ _)) hAb hhb
      (by linarith only [hK1, hρ2, hc1]) (by linarith only [hK1, hρr])
  · -- an action term `(j, z)`
    have hjn' : j ≤ G.n := hjn
    have hdA := pair_deep hmM hvd hdN hdN' h10 h10' hab hab' hR k hk hsub OD OD' hNt hτ
    have hLj : ((G.S.L ^ j : ℕ) : ℤ) + 3 ≤ 12 * (P : ℤ) := by
      have h3 : G.S.L ^ j ≤ P := Nat.pow_le_pow_right hLpos (by omega : j ≤ G.S.mM + G.n)
      have : G.S.L ^ j + 3 ≤ 12 * P := by omega
      exact_mod_cast this
    have hzc : z ∈ fineSet G.T (actCube G.S j z) :=
      ⟨z, fun μ => by rw [sub_self]; unfold Blocks.cd; simp, rfl⟩
    have hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1) → ofs z w ∈ G.X := fun w hw =>
      hdA z hzc w fun ν => (hw ν).trans (by linarith only [hLj])
    have hcs : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T : ℤ) := by
      have h1 := sixtyP_lt h10
      have h3 : G.S.L ^ j ≤ P := Nat.pow_le_pow_right hLpos (by omega : j ≤ G.S.mM + G.n)
      have : 2 * (G.S.L ^ j + 1) < SequenceAverages.N0 G.T := by omega
      exact_mod_cast this
    have hcs' : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T' : ℤ) := by
      have h1 := sixtyP_lt' hmM h10'
      have h3 : G.S.L ^ j ≤ P := Nat.pow_le_pow_right hLpos (by omega : j ≤ G.S.mM + G.n)
      have : 2 * (G.S.L ^ j + 1) < SequenceAverages.N0 G.T' := by omega
      exact_mod_cast this
    have hX3 : ∀ x ∈ DirectAction.cubeX G.T.L j z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3) → ofs x w ∈ G.X :=
      fun x hx w hw => hdA x ⟨x, hx, rfl⟩ w fun ν => (hw ν).trans (by linarith only [hLj, Int.natCast_nonneg (G.S.L ^ j)])
    exact hPr G Q hj hj' hmM hmcS _ _ (cZ _ hj) (cZ' _ hj') hW hWW hΩ hΩX hmMj _ (cube_hvd Q hvd) hmn' hsm hsm'
      (fun i hi => cube_hrad h10 h10' hmM _ rfl i (by omega)) hRM hΩDX hΩDD hΩW
      (cubeR (SequenceAverages.hS G.T) G.n) hR1 hbox (cubeR_N h10) (cubeR_N' hmM h10')
      (fun i hi => cubeR_RR (G := G) i (by omega)) (fun i hi => cubeR_rad (G := G) i (by omega))
      (fun i hi => cubeR_b (G := G) hh i (by omega))
      (fun d => (cube_hRs h10 h10' hmM hh ((G.minSeq_scale_le hj Q.mc_le _ d).trans (by omega))).1)
      (fun d => (cube_hRs h10 h10' hmM hh ((G.minSeq_scale_le hj Q.mc_le _ d).trans (by omega))).2)
      (fun d i _ => cube_hNbig h10 hh _ i)
      (fun d i _ => cube_hNbig' h10' hmM hh ((SequenceAverages.L_eq _).symm.trans G.hL) _ i)
      hSL hSame hϱ hM hβd hj hj' hj1 le_rfl hZ hZ' hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
      (hα₁a.trans (min_le_right _ _)) E E' z (box_far_pair G.S hmk hM6 OD hτ.1 hτ.2.1)
      (box_far_pair G.S' hmk' hM6' OD' hτ'.1 hτ'.2.1) hdeep hcs hcs' hX3 h A δA h' A' δA'
      hhA' hAl hhl hAl' hhl' hγ hα (hαγ.trans (min_le_right _ _)) hAb hhb
      (by linarith only [hK2, hρ2, hc2]) (by linarith only [hK2, hρr])

end WGrid
end GridMaps
end CoreLean
