module

public import CoreLean.LAIIF31
public import CoreLean.LAIIF26
public import CoreLean.LASpaceChoicePush
public import CoreLean.LAStepGridGeo
public import CoreLean.LAIIF38
public import CoreLean.LADerivedMapS

@[expose] public section

/-! # The representatives of the second setting of a grid map of the step

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps (l. 11620): the transport of a representative
`(U, A', K, ψ, p)` of a pair on `Z` is a representative of the transported pair on `Z'`.
* `PairSetting.eq_transport` : the pair settings of two settings of the step with the same `B_r` are the same.
* `GridCond`, `GridGood` : the conditions on the constants `P₀` of `def:derived-minimiser` used by the grid maps; their
  numbers depend on `G` and `L` only.
* `rep_dev_lieC` : the deviations of the derived data of a representative on the unions of cubes in `Z` lie in `𝔤^c`.
* `StepGrid.rep` : the transported representative. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge
  RetainedSmallField

variable {N : ℕ} [NeZero N]

/-! ### The pair settings -/

/-- The constants of `def:derived-minimiser` are determined by their numbers. -/
theorem RetainedSmallField.DerivedConstants.eq_of_same {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ}
    {P P' : DerivedConstants hG L} (h : P.SameNumbers P') : P = P' := by
  cases P; cases P'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rfl

/-- **The pair settings of two sequences with the same numbers** are transports of each other. -/
theorem RetainedSmallField.PairSetting.eq_transport {G : GaugeGroup N} {hG : G.LieInput} {S S' : SeqDom}
    {Q : PairSetting hG S} {Q' : PairSetting hG S'} {L₀ : ℕ} {P₀ : DerivedConstants hG L₀} {ν : RetainedUnit.SettingNumbers} {κ : ℝ}
    (h : Q.HasNumbers P₀ ν κ) (h' : Q'.HasNumbers P₀ ν κ) (hBr : Q'.Br = Q.Br) (hL : S'.L = S.L) (hmM : S'.mM = S.mM)
    (hmc : Q.mc ≤ S'.mT) : Q' = Q.transport S' hL hmM hmc := by
  have hP : Q'.P = Q.P.recast hL := by
    refine DerivedConstants.eq_of_same ?_
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h.P_eq
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h'.P_eq
    exact ⟨b1.trans a1.symm, b2.trans a2.symm, b3.trans a3.symm, b4.trans a4.symm, b5.trans a5.symm, b6.trans a6.symm,
      b7.trans a7.symm, b8.trans a8.symm, b9.trans a9.symm, b10.trans a10.symm, b11.trans a11.symm, b12.trans a12.symm,
      b13.trans a13.symm, b14.trans a14.symm, b15.trans a15.symm, b16.trans a16.symm⟩
  have hβ := h'.βd_eq.trans h.βd_eq.symm
  have hl := h'.layer_eq.trans h.layer_eq.symm
  have hb := h'.block_eq.trans h.block_eq.symm
  have hm := h'.mc_eq.trans h.mc_eq.symm
  have hκ := h'.κ₁_eq.trans h.κ₁_eq.symm
  clear h h'
  cases Q'
  dsimp only at hP hβ hl hb hm hκ hBr
  subst hP hβ hl hb hm hκ hBr
  rfl

namespace RetainedUnit

open GridMaps GridMaps.WGrid

/-! ### The conditions on the constants -/

/-- The condition of a grid-map theorem with the numbers `(c, C, r)` on the constants of `def:derived-minimiser`. -/
def GridCond {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ} (c C r : ℝ) (P : DerivedConstants hG L) : Prop :=
  C * P.C_d * P.aV1' ≤ P.C_d' * min P.aV1 r ∧ (L : ℝ) ^ 2 * (P.B₃ * (C * P.C_d * P.aV1')) ≤ c * P.C_d'

/-- **The conditions of the grid maps on the constants `P₀`**: the numbers are those of the critical configurations of the
cells, of the cubes, and of the derived configurations at a transported pair, and depend on `G` and `h` only. -/
structure GridGood (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) {L : ℕ}
    (P₀ : DerivedConstants hG L) : Prop where
  crit : GridCond (LAc.ch3_1 (critical_transported G hG hGc hconn h hh)) (LAc.ch3_2 (critical_transported G hG hGc hconn h hh))
    (LAc.ch3_3 (critical_transported G hG hGc hconn h hh)) P₀
  cube : GridCond (cubeC G hG hGc hconn h hh).1 (cubeC G hG hGc hconn h hh).2.1 (cubeC G hG hGc hconn h hh).2.2 P₀
  dev : GridCond (LAc.ch3_1 (derivedBoundsA_map_S G hG hGc hconn h hh)) (LAc.ch3_2 (derivedBoundsA_map_S G hG hGc hconn h hh))
    (LAc.ch3_3 (derivedBoundsA_map_S G hG hGc hconn h hh)) P₀

/-- The condition for the constants with the same numbers. -/
theorem GridCond.same {G : GaugeGroup N} {hG : G.LieInput} {L L₀ : ℕ} {c C r : ℝ} {P₀ : DerivedConstants hG L₀}
    (h : GridCond c C r P₀) {P : DerivedConstants hG L} (hP : P.SameNumbers P₀) (hL : L = L₀) : GridCond c C r P := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8, -, h10, -⟩ := hP
  unfold GridCond at h ⊢
  rw [h5, h6, h7, h8, h10, hL]
  exact h

/-! ### The sizes of the tori and the cubes -/

/-- The sizes for the smaller orders. -/
theorem _root_.CoreLean.GridMaps.GridSizesA.mono {G : WGrid} {a mc m m' m₁ : ℕ} (h : GridSizesA G a mc m m₁)
    (hm : m' ≤ m) : GridSizesA G a mc m' m₁ := by
  have hp : ∀ i j : ℕ, i ≤ j → G.S.L ^ i ≤ G.S.L ^ j := fun i j hij => Nat.pow_le_pow_right G.S.Lpos hij
  have h1 := hp (a + (m' - 1)) (a + (m - 1)) (by omega)
  have h2 := hp (mc + m') (mc + m) (by omega)
  have h3 := hp m' m hm
  have h4 := hp (m' + 1) (m + 1) (by omega)
  exact
    { hab := by have := h.hab; omega
      hab' := by have := h.hab'; omega
      hL5 := by have := h.hL5; omega
      hL5' := by have := h.hL5'; omega
      hm0 := by have := h.hm0; omega
      hm0' := by have := h.hm0'; omega
      hszD := by have := h.hszD; omega
      hszD' := by have := h.hszD'; omega
      hsm := by have := h.hsm; omega
      hsm' := by have := h.hsm'; omega
      hsz := by have := h.hsz; omega
      hsz' := by have := h.hsz'; omega
      hrad := fun i hi => h.hrad i (hi.trans hm)
      hrad3 := fun i hi => h.hrad3 i (hi.trans hm)
      hr := fun i hi => h.hr i (hi.trans_le hm)
      hN := h.hN
      hN' := h.hN' }

/-- The side of the cubes of `π_j` as an odd multiple of `a₀`. -/
lemma gridSide_odd (S : SeqDom) (j : ℕ) : gridSide S (S.L ^ S.mM) j =
    ((2 * Blocks.half S.L (S.mM + j) + 1 : ℕ) : ℝ) * SequenceAverages.a0 S := by
  rw [GridMaps.half_add, GridMaps.gridSide_eq_piSide, WalkFamilies.piSide_eq]

/-! ### The deviations of a representative -/

/-- **The deviations of the derived data of a representative lie in `𝔤^c`** (`union_dev_facts`), for every order `m ≤ j` and
every union of cubes of `π_{m−1}` in `X`. -/
theorem rep_dev_lieC (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
      {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ},
      0 ≤ α₀ → 0 < α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c → PairSpaceRep Q j X α₀ α₁ γ₀ q U A' →
    ∀ m (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), 1 ≤ m → m ≤ j → Z ⊆ X →
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
      ∀ cb, derivedDeviation S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (supportedConfigValue S (fineSet S X) U))
        (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (pairConfig S q)) cb ∈ G.lieC := by
  obtain ⟨c, K, hc, -, hF⟩ := union_dev_facts G hG hGc R₀ P₀ hP₀
  refine ⟨c, hc, ?_⟩
  intro S Q hL hSame hϱ hM j X α₀ α₁ γ₀ q U A' h0 h1 hc0 hc1 hrep m hmk Z hm1 hmj hZX hZ cb
  have hUb : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := by
    intro μ x
    unfold supportedConfigValue
    split_ifs with h
    · exact hrep.real_mem _
    · exact G.carrier.one_mem
  have hL3 := S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsp : 0 < sp S.L S.k m := Lattices.sp_pos (by omega) m
  have hspj : sp S.L S.k m ≤ sp S.L S.k j := by
    unfold sp eta
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hmj) (by positivity)
  have hmcM : Q.mc + 1 ≤ S.mM := by
    refine (Nat.pow_le_pow_iff_right (by omega : 1 < S.L)).1 (le_trans ?_ hM)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  -- the bonds of `Z` are bonds of `X`
  have hb : ∀ b : supportBondSet (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z),
      (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S X) := fun b => ⟨hZX b.property.1, hZX b.property.2⟩
  have hv : ∀ b (h : (b : Fin 4 × Site (SequenceAverages.N0 S)) ∈ supportBondSet S (fineSet S X)),
      formValue S X A' b.1 b.2 = A' ⟨b, h⟩ := fun b h => dite_eq_left h
  have hA : ∀ b : Fin 4 × Site (SequenceAverages.N0 S), b ∈ supportBondSet S (fineSet S X) →
      sp S.L S.k m * ‖formValue S X A' b.1 b.2‖ ≤ α₁ := fun b h => by
    have h2 : ‖formValue S X A' b.1 b.2‖ ≤ sup1On S X (formValue S X A') :=
      le_supOn (f := fun q : Fin 4 × Site (SequenceAverages.N0 S) => ‖formValue S X A' q.1 q.2‖)
        (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1) (a := b) h
    exact ((mul_le_mul_of_nonneg_right hspj (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 (hsp.le.trans hspj))).trans hrep.form_sup
  have hside : gridSide S (S.L ^ S.mM) (m - 1) = gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (m - 1)) := by
    rw [GridMaps.gridSide_eq_piSide, GridMaps.gridSide_eq_piSide, WalkFamilies.piSide_eq, WalkFamilies.piSide_eq,
      show S.mM + (m - 1) = Q.mc + (S.mM - Q.mc + (m - 1)) by omega]
  have hplaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α₀ * (SequenceAverages.a0 S / sp S.L S.k m) ^ 2 := fun μ ν x hμν hp => by
    refine (hrep.real_plaq μ ν x hμν ⟨hZX hp.1, hZX hp.2.1, hZX hp.2.2.1, hZX hp.2.2.2⟩).trans ?_
    have ha := CoreLean.SequenceAverages.a0_pos S
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos ha (hsp.trans_le hspj)).le
      (div_le_div_of_nonneg_left ha.le hsp hspj) 2) h0
  have hd := (hF S Q hL hSame hϱ hM m hmk (S.mM - Q.mc + (m - 1)) (by omega) (by have := S.mM_le; omega) Z
    (hside ▸ hZ) (supportedConfigValue S (fineSet S X) U) hUb α₀ α₁ h0 h1 hc0 hc1 hplaq
    (fun b => formValue S X A' b.val.1 b.val.2)
    (fun b => (hv _ (hb b)).symm ▸ hrep.form_mem _) fun b => hA _ (hb b)).2.2.1 cb
  have e : restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) (pairConfig S q) =
      supportMove (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (supportedConfigValue S (fineSet S X) U)) (fun b => formValue S X A' b.val.1 b.val.2) := by
    funext b
    show supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2 =
      expU ((Complex.I * aC S) • formValue S X A' b.val.1 b.val.2) * supportedConfigValue S (fineSet S X) U b.val.1 b.val.2
    have e1 : supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), hb b⟩ := dite_eq_left (hb b)
    have e2 : supportedConfigValue S (fineSet S X) U b.val.1 b.val.2 = U ⟨(b.val.1, b.val.2), hb b⟩ := dite_eq_left (hb b)
    rw [e1, e2, hv _ (hb b)]
    exact hrep.rep _
  rw [e]
  exact hd

/-! ### The transported representative -/

/-- A union of cubes of `π_j` as a union of cubes with an odd multiple of `a₀` as its side. -/
lemma cubes_odd {S : SeqDom} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X)
    {H : ℕ} (hH : H = Blocks.half S.L (S.mM + j)) :
    ∃ C ⊆ Lat (ellT S.L S.mT) (((2 * H + 1 : ℕ) : ℝ) * SequenceAverages.a0 S),
      X = cubesOf S (((2 * H + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  subst hH
  rw [gridSide_odd] at hX
  exact hX

/-- **The transport of a representative along a grid map**: the representative, the gauges of its boxes, the forms of the
second entry, and the antisymmetry of `K`; `hdev` is the conclusion of `rep_dev_lieC`. -/
theorem _root_.CoreLean.GridMaps.WGrid.rep_push {G : WGrid} {GG : GaugeGroup N} {hG : GG.LieInput} (hGc : IsClosed GG.mats)
    (hconn : IsConnected (GG.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {h : ℕ} (hh : 1 ≤ h) (hGh : hS G.T = h)
    {Q : PairSetting hG G.S} {Q' : PairSetting hG G.S'} (hmM : G.S'.mM = G.S.mM) (hmc' : Q.mc ≤ G.S'.mT)
    (hQ' : Q' = Q.transport G.S' G.hL hmM hmc') (hP : Q.P.Good)
    (hcond : GridCond (LAc.ch3_1 (derivedBoundsA_map_S GG hG hGc hconn h hh))
      (LAc.ch3_2 (derivedBoundsA_map_S GG hG hGc hconn h hh)) (LAc.ch3_3 (derivedBoundsA_map_S GG hG hGc hconn h hh)) Q.P)
    (hmcM : Q.mc + 1 ≤ G.S.mM) (hvdn : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ) {j : ℕ}
    (hjn : j ≤ G.n + 1) (hSz : ∀ m, 1 ≤ m → m ≤ j → GridSizesA G G.S.mM Q.mc m Q.P.m₁)
    (hMesh : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc) (hϱ : Q.P.ϱ ≤ ((27 * G.S.L ^ Q.mc : ℕ) : ℝ))
    (hTor : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T.mT) (hTor' : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T'.mT) {H : ℕ}
    {C : Set (Tor (ellT G.S.L G.S.mT))} {C' : Set (Tor (ellT G.S'.L G.S'.mT))}
    (hC : C ⊆ Lat (ellT G.S.L G.S.mT) (((2 * H + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S))
    (hC' : C' ⊆ Lat (ellT G.S'.L G.S'.mT) (((2 * H + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S'))
    {X : Set (Tor (ellT G.S.L G.S.mT))} {X' : Set (Tor (ellT G.S'.L G.S'.mT))}
    (hXc : X = cubesOf G.S (((2 * H + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S) C)
    (hXc' : X' = cubesOf G.S' (((2 * H + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S') C')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (hNj : 4 * (G.S.L ^ j + 2) < SequenceAverages.N0 G.S) (hNj' : 4 * (G.S.L ^ j + 2) < SequenceAverages.N0 G.S')
    (hw' : boxWidth G.S' j = boxWidth G.S j) (hwo : Odd (boxWidth G.S j)) (hwN' : boxWidth G.S j ∣ SequenceAverages.N0 G.S')
    (hlat : ∀ y ∈ G.X, (∀ μ, boxWidth G.S j ∣ (G.τ.map y μ).val) → ∀ μ, boxWidth G.S j ∣ (y μ).val)
    (hside : ∀ B, boxSide G.S' j B = boxSide G.S j B) {α₀ α₁ : ℝ} {q r : PairOn (N := N) G.T X}
    {K : Form2 N (SequenceAverages.N0 G.T)} {ψ : Form0 N (SequenceAverages.N0 G.T)} {p : Form1 N (SequenceAverages.N0 G.T)}
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀ q r.1 r.2)
    (hbox : ∀ B : CoverGridBox, PairBox G.S X j B → WalkFamilies.BoxGaugeG GG G.S
      (supportedConfigValue G.S (fineSet G.S X) r.1) j B (boxSide G.S j B / sp G.S.L G.S.k j * Q.Br * α₀))
    (hdiv : DivergenceFormsOn G.S hG Q.βd X (supportedConfigValue G.S (fineSet G.S X) r.1) j α₀ (formValue G.S X q.2) K ψ p)
    (hskew : ∀ μ ν x, K ν μ x = -K μ ν x)
    (hdev : ∀ m (hmk : m ≤ G.S.k) (Z : Set (Tor (ellT G.S.L G.S.mT))), 1 ≤ m → m ≤ j → Z ⊆ X →
      IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (m - 1)) Z →
      ∀ cb, derivedDeviation G.S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
        (restrictSupport (derivedReblock G.S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock G.S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (supportedConfigValue G.S (fineSet G.S X) r.1))
        (restrictSupport (derivedReblock G.S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock G.S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (pairConfig G.S q)) cb ∈ GG.lieC) :
    PairSpaceRep Q' j X' α₀ α₁ α₀ (pairPush hXX hXX' q) (pairPush hXX hXX' r).1 (pairPush hXX hXX' r).2 ∧
    (∀ B : CoverGridBox, PairBox G.S' X' j B → WalkFamilies.BoxGaugeG GG G.S'
      (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) j B
        (boxSide G.S' j B / sp G.S'.L G.S'.k j * Q'.Br * α₀)) ∧
    DivergenceFormsOn G.S' hG Q'.βd X' (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) j α₀
      (formValue G.S' X' (pairPush hXX hXX' q).2) (fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν)))
      (G.τ.transport (fineSet G.T X) 0 ψ) (fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ))) ∧
    ∀ μ ν x, G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm ν) (G.τ.σ.symm μ)) x =
      -G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν)) x := by
  subst hQ'
  -- the configurations correspond on `X̂`
  have hpush : ∀ r : PairOn (N := N) G.T X, ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ →
      pairConfig G.T' (pairPush hXX hXX' r) (G.τ.σ μ) (G.τ.map y) = pairConfig G.T r μ y :=
    fun r μ y hy => pairConfig_push hXX hXX' r (hXX hy.1) μ
  -- the derived configurations at the transported pair
  have hder : DerivedBounds G.S' (Q.P.recast G.hL) Q.mc hmc' Q.m₁_le j X' α₀
      (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) (pairConfig G.S' (pairPush hXX hXX' q)) := by
    subst hXc
    have hT := (LAc.choose3' (derivedBoundsA_map_S GG hG hGc hconn h hh) rfl rfl rfl).2.2.2 G hGh Q.P hP hcond.1 hcond.2
      Q.mc_le hmc' Q.m₁_le hmcM G.S.mM_le (hmM.symm.le.trans G.S'.mM_le) hvdn hjn hSz hMesh hϱ hTor hTor' hC hXX hXX'.symm α₀
      (supportedConfigValue G.T (fineSet G.T _) r.1) (pairConfig G.T q) _ _ (hpush r) (hpush q) hdev hrep.derived
    have hA : ∀ (a : ℕ) (_ : a = G.S'.mM) {P : DerivedConstants hG G.S'.L} {mc : ℕ} {h₁ : mc ≤ G.S'.mT} {h₂ : P.m₁ ≤ mc}
        {U₀ V₀ : Config N (SequenceAverages.N0 G.S')}, DerivedBoundsA G.S' hG a P mc h₁ h₂ j X' α₀ U₀ V₀ →
        DerivedBounds G.S' P mc h₁ h₂ j X' α₀ U₀ V₀ := by rintro a rfl P mc h₁ h₂ U₀ V₀ h; exact h
    exact hA _ hmM.symm hT
  refine ⟨?_, ?_, ?_, fun μ ν x => transport_skew G.τ _ hskew _ _ x⟩
  · exact pairSpaceRep_push (Q := Q) rfl hC hC' hXc hXc' hXX hXX' hNj hNj' q r hrep
      (boxes_push hC hC' hXc hXc' hXX hXX' hw' hwo hwN' hlat hside (hpush r) Q.Br Q.Br α₀ rfl hrep.real_boxes) hder
  · exact boxesG_push hC hC' hXc hXc' hXX hXX' hw' hwo hwN' hlat hside (hpush r) Q.Br Q.Br α₀ rfl hbox
  · subst hXc hXc'
    exact divForms_toS' (DivergenceFormsOn.map G.τ hG Q.βd G.hL G.hk G.aC_eq hC hC' hXX hXX' j hNj hNj' α₀
      (hpush r) (fun μ y hy => formValue_push hXX hXX' q (hXX hy.1.1) μ)
      (fun μ ν y hy => by
        beta_reduce; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact G.τ.transport_map 0 (K μ ν) hy (hXX hy)) (fun y hy => G.τ.transport_map 0 ψ hy (hXX hy))
      (fun μ y hy => by
        beta_reduce; rw [Equiv.symm_apply_apply]; exact G.τ.transport_map 0 (p μ) hy.1.1 (hXX hy.1.1)) (divForms_toT hdiv))

namespace StepGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}
  (D : StepGrid 𝒢 𝒢' O O' Z Z')

include D

/-- The fine sites of `Z` lie in `X̂`. -/
lemma sub_X : fineSet D.W.T Z ⊆ D.W.X := GridMaps.sub_nearZ 𝒢.S n Z

/-- The image of the fine sites of `Z`. -/
lemma onto_T : D.W.τ.map '' fineSet D.W.T Z = fineSet D.W.T' Z' := D.onto

/-- **The transported pair** of a pair on `Z`, as a pair on `Z'` of the second setting. -/
def push (q : PairOn (N := N) 𝒢.S Z) : PairOn (N := N) 𝒢'.S Z' :=
  pairPush (G := D.W) D.sub_X D.onto_T q

omit D in
/-- The second pair setting is the transport of the first one. -/
theorem Q_eq (hBr : 𝒢'.Q.Br = 𝒢.Q.Br) (hmc : 𝒢.Q.mc ≤ 𝒢'.S.mT) :
    𝒢'.Q = 𝒢.Q.transport 𝒢'.S (L_same 𝒢 𝒢') (mM_same 𝒢 𝒢') hmc :=
  PairSetting.eq_transport 𝒢.numbers 𝒢'.numbers hBr _ _ hmc

omit D in
/-- The widths of the boxes of `π_{n+1}` agree. -/
lemma boxWidth_same (j : ℕ) : boxWidth 𝒢'.S j = boxWidth 𝒢.S j := by
  unfold boxWidth; rw [L_same 𝒢 𝒢', mM_same 𝒢 𝒢']

omit D in
lemma boxWidth_odd (j : ℕ) : Odd (boxWidth 𝒢.S j) := by
  unfold boxWidth; exact 𝒢.S.L_odd.pow.mul 𝒢.S.L_odd.pow

omit D in
lemma boxWidth_dvd (hj' : n < 𝒢'.S.k) : boxWidth 𝒢.S (n + 1) ∣ SequenceAverages.N0 𝒢'.S := by
  rw [← boxWidth_same (𝒢' := 𝒢')]
  unfold boxWidth
  rw [← pow_add]
  exact pow_dvd_N0 𝒢'.S hj' le_rfl

omit D in
lemma boxSide_same (j : ℕ) (B : CoverGridBox) : boxSide 𝒢'.S j B = boxSide 𝒢.S j B := by
  unfold boxSide gridSide; rw [L_same 𝒢 𝒢', mM_same 𝒢 𝒢', k_same 𝒢 𝒢']

omit D in
/-- `4(L^{n+1} + 2) < N₀`. -/
lemma four_lt (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (hj : n < 𝒢.S.k) :
    4 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢.S := by
  have h1 := N0_large 𝒢.wide hj
  have h2 : 𝒢.S.L ^ (n + 1) ≤ 𝒢.S.L ^ (𝒢.S.mM + n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (by omega)
  have h3 : 1 ≤ 𝒢.S.L ^ (n + 1) := Nat.one_le_pow _ _ 𝒢.S.Lpos
  omega

/-- **The transported representative** (see the module documentation): for constants `P₀` with the conditions `GridGood`
and small radii. -/
theorem exists_rep (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀)
    (hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb) (hM : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM)
    (hBr : 𝒢'.Q.Br = 𝒢.Q.Br) (hZ : 𝒢.ZCond Z) (hZ' : 𝒢'.ZCond Z') {α₀ α₁ : ℝ} (h0 : 0 < α₀) (h1 : 0 < α₁)
    (hc0 : (𝒢.S.L : ℝ) ^ 2 * α₀ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose)
    (hc1 : (𝒢.S.L : ℝ) * α₁ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose) {q : PairOn (N := N) 𝒢.S Z}
    {U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ}
    {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
    {p : Form1 N (SequenceAverages.N0 𝒢.S)} (hr : 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z α₀ α₁ q U A' K ψ p) :
    𝒢'.StepRep 𝒢'.Q.Br 𝒢'.Q.one_le_Br Z' α₀ α₁ (D.push q)
      (D.push (U, A')).1 (D.push (U, A')).2
      (fun μ ν => D.W.τ.transport (fineSet D.W.T Z) 0 (K (D.W.τ.σ.symm μ) (D.W.τ.σ.symm ν))) (D.W.τ.transport (fineSet D.W.T Z) 0 ψ)
      (fun μ => D.W.τ.transport (fineSet D.W.T Z) 0 (p (D.W.τ.σ.symm μ))) := by
  have hL28 : 28 ≤ 𝒢.S.L := by rw [𝒢.L_eq]; exact D.L_ge
  have hmcM : 𝒢.Q.mc + 1 ≤ 𝒢.S.mM := by
    refine (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 (le_trans ?_ hM)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hmT : 𝒢.S.mM ≤ 𝒢'.S.mT := (mM_same 𝒢 𝒢').symm.le.trans 𝒢'.S.mM_le
  have hQ' := Q_eq (𝒢 := 𝒢) (𝒢' := 𝒢') hBr ((Nat.le_succ _).trans (hmcM.trans hmT))
  have hhS : hS 𝒢.S = hS R₀ := by
    have h1 := SequenceAverages.L_eq 𝒢.S
    have h2 := SequenceAverages.L_eq R₀
    have h3 := 𝒢.L_eq
    omega
  have hH' : Blocks.half 𝒢.S.L (𝒢.S.mM + (n + 1)) = Blocks.half 𝒢'.S.L (𝒢'.S.mM + (n + 1)) := by
    rw [L_same 𝒢 𝒢', mM_same 𝒢 𝒢']
  obtain ⟨C, hC, hZe⟩ := cubes_odd hZ.2.2.cubes rfl
  obtain ⟨C₂, hC₂, hZe'⟩ := cubes_odd hZ'.2.2.cubes hH'
  have hNj := four_lt 𝒢 hj
  have hNj' : 4 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢'.S := by
    rw [← L_same 𝒢 𝒢']; exact four_lt 𝒢' hj'
  have hwide : ∀ 𝒦 : SeqDom, 10 * 𝒦.L ^ 𝒦.mM < 𝒦.L ^ 𝒦.mT → 𝒦.L = 𝒢.S.L → 𝒦.mM = 𝒢.S.mM →
      10 * 𝒢.S.L ^ 𝒢.Q.mc < 𝒢.S.L ^ 𝒦.mT := fun 𝒦 h e1 e2 => by
    rw [e1, e2] at h
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right 𝒢.S.Lpos ((Nat.le_succ _).trans hmcM))).trans_lt h
  have hMesh : 𝒢.S.L * 𝒢.Q.P.R₂ * 𝒢.S.L ^ 𝒢.Q.P.m₁ ≤ 𝒢.S.L ^ 𝒢.Q.mc := by
    have h := 𝒢.Q.isMc.1.L_mul_R₂_mul_M₁_le
    rw [𝒢.Q.layer_R₂, 𝒢.Q.layer_M₁] at h
    exact_mod_cast h
  have hϱ27 : 𝒢.Q.P.ϱ ≤ ((27 * 𝒢.S.L ^ 𝒢.Q.mc : ℕ) : ℝ) := by
    push_cast
    exact hϱ.trans 𝒢.Q.isMc.1.ϱb_le
  have hmM2 : 2 ≤ 𝒢.S.mM := by
    by_contra h
    have h1 : 𝒢.S.L ^ 𝒢.S.mM ≤ 𝒢.S.L ^ 1 := Nat.pow_le_pow_right 𝒢.S.Lpos (by omega)
    have h2 : 2 * (27 + 𝒢.S.L) * 1 ≤ 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ 𝒢.S.Lpos)
    rw [pow_one] at h1
    omega
  have hSz := D.sizesA hmM2 hM 𝒢.Q.m₁_le
  have h := WGrid.rep_push (G := D.W) hGc hconn hh hhS (mM_same 𝒢 𝒢') _ hQ' (good_of_same hP₀ 𝒢.L_eq 𝒢.numbers.P_eq)
    (hPG.dev.same 𝒢.numbers.P_eq 𝒢.L_eq) hmcM D.vdvd le_rfl (fun m _ hm => hSz.mono hm) hMesh hϱ27 (hwide 𝒢.S 𝒢.wide rfl rfl)
    (hwide 𝒢'.S 𝒢'.wide (L_same 𝒢 𝒢') (mM_same 𝒢 𝒢')) hC hC₂ hZe hZe' D.sub_X D.onto_T hNj hNj' (boxWidth_same _)
    (boxWidth_odd _) (boxWidth_dvd hj') D.lat_corr (boxSide_same _) (r := (U, A')) hr.rep hr.boxes hr.div hr.skew
    ((rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose_spec.2 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq hϱ hM h0.le h1 hc0 hc1 hr.rep)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end StepGrid
end RetainedUnit
end CoreLean
