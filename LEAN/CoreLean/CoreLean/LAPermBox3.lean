module

public import CoreLean.LAPermBox2
public import CoreLean.LAKCube11

@[expose] public section

/-! # The functions `F^Z` of a contributing term of `𝖪_□` and of its image agree

BALABAN_CORE.tex, `lem:permuted-grid-maps`. `boxF_full_triple` and `boxF_full_pair` at the box `Z = Z_τ` of a contributing term `τ` of
`𝖪_□` and the box `Z' = Z_{τ'}` of its image, with the geometry of `cubeBox_grid` (`box_sites`, `box_minimal`, `box_inner`,
`triple_deep`, `pair_deep`), for configurations `C`, `C'` which correspond at the bonds of `Z`, `C` small on `Z` in some gauge.
* `boxF_cube_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The functions `F^Z` of a contributing term of `𝖪_□` and of its image agree** (see the module documentation). -/
theorem boxF_cube_grid {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a cr rr : ℝ, 0 < a ∧ 0 < cr ∧ 0 < rr ∧
    ∀ (G : WGrid) (hmM : G.S'.mM = G.S.mM)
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
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X → (∀ b, p.1 b ∈ Gg.carrier) → (∀ b, p.2 b ∈ Gg.lie) →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      (hreg : ∀ j, 1 ≤ j → j ≤ G.n → ∃ (E₀ κ : ℝ) (T : OldFamily (S := G.S) Q j α₀ α₁ E₀ κ)
        (T' : OldFamily (S := G.S') (Q.transport G.S' G.hL hmM hmcS) j α₀ α₁ E₀ κ), E j = T.E ∧ E' j = T'.E ∧ ∀ X, T.dom.set X ⊆ 𝒟 j X)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k),
        ZoneChart G.S' (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) τ.scale hj)
      (τ : OldTerm G.S) (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ) (hj : τ.scale ≤ G.S.k)
      (hj' : (G.termMap τ).scale ≤ G.S'.k)
      (hnn : G.τ.σ = 1 ∨ ∀ l, 4 * SequenceAverages.hS G.T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS G.T) G.T.mT G.T.k l)
      (C : Config N (SequenceAverages.N0 G.S)) (C' : Config N (SequenceAverages.N0 G.S'))
      (hC : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' box G.S G.n τ) μ → C' (G.τ.σ μ) (G.τ.map x) = C μ x)
      {rZ : ℝ} (hrZ1 : rZ ≤ rr) (hrZ2 : rZ ≤ cr * min α₀ α₁)
      (hex : ∃ v B, SmallInGauge Q (box G.S G.n τ) τ.scale hj rZ C v B),
      boxF (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n (G.termMap τ)) (G.termMap τ).scale hj' rZ
          (boxFn E' (G.termMap τ) hj' (cZ' _ hj')) C' =
        boxF Q (box G.S G.n τ) τ.scale hj rZ (boxFn E τ hj (cZ τ hj)) C := by
  obtain ⟨a₁, c₁, r₁, ha₁, hc₁, hr₁, hT⟩ := boxF_full_triple (hG := hG) hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, r₂, ha₂, hc₂, hr₂, hPr⟩ := boxF_full_pair (hG := hG) hGc hconn R₀ P₀ hP₀
  refine ⟨min a₁ a₂, min c₁ c₂, min r₁ r₂, lt_min ha₁ ha₂, lt_min hc₁ hc₂, lt_min hr₁ hr₂, ?_⟩
  intro G hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s Y hR k hk hsub hkX hk' OD OD' hNt Q hmcS hSL hSame
    hϱ hM hβd α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' τ hτ hj hj' hnn C C' hC rZ hrZ1 hrZ2 hex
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
  have hZ := box_cubeUnion G.S hmk OD hτ.2.1
  have hZ' := box_cubeUnion G.S' hmk' OD' hτ'.2.1
  have hM6 : 6 ≤ G.S.L ^ G.S.mM := by
    have h1 := G.hMw
    have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos
    omega
  have hM6' : 6 ≤ G.S'.L ^ G.S'.mM := by rw [show G.S'.L = G.S.L from G.hL, hmM]; exact hM6
  have hm0 : 0 ≤ min α₀ α₁ := (lt_min hα₀ hα₁).le
  have hrc1 : rZ ≤ c₁ * min α₀ α₁ := hrZ2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0)
  have hrc2 : rZ ≤ c₂ * min α₀ α₁ := hrZ2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0)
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
      ⟨(OD.Zs_sub j hzZs).1, hzX⟩ ⟨(OD'.Zs_sub j hzZs').1, hzX'⟩ hXX hXX' (fun p hp => hE j X z hτ.1 hXY hXX hXX' p (h𝒟 X hp)) hX4 hnn C C' hC
      (hrZ1.trans (min_le_left _ _)) hrc1 hex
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
      (box_far_pair G.S' hmk' hM6' OD' hτ'.1 hτ'.2.1) hdeep hcs hcs' hX3 hnn C C' hC
      (hrZ1.trans (min_le_right _ _)) hrc2 hex

end WGrid
end GridMaps
end CoreLean

end
