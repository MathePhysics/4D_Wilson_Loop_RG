module

public import CoreLean.RetainedCubeSmallField
public import CoreLean.WalkUnitsSecG
public import CoreLean.WalkUnitsHS
public import CoreLean.WalkNeighbourCount

@[expose] public section

/-! The cube of a walk factor and the estimates used to bound its units. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SFBounds SmallFieldBlocks SequenceAverages SequenceOperators
  PairConcrete Transports SFBox NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "K[" y "]" => (S.L ^ S.toDomSeq.sc (y : Bp S).1)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- Determining blocks meeting the four-spacing neighbourhood of a site. -/
def walkCubeNearBlocks (p : Bp S) : Finset (Bp S) := by
  classical
  exact Finset.univ.filter fun w => ∃ z ∈ block[w], Blocks.dinf z p.1 ≤ 4 * K[p]

/-- The enlarged determining block used in the local Hölder estimates. -/
def walkCubeEnlargedBlock (p : Bp S) : Set Fine :=
  {z | Blocks.dinf z p.1 < K[p]}

/-- Hölder seminorm of a real cutoff on the fine torus. -/
def walkCubeCutoffHolder (j : ℕ) (β : ℝ) (φ : Fine → ℝ) : ℝ :=
  holderNorm S.L j (RelativeAverage.oneC (N := 1)) β
    (fun (_ : Unit) z => (φ z : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))

/-- The translated argument of the signed covariant difference. -/
def walkCubeShift (b : Bool) (i : Fin 4) (x : Fine) : Fine :=
  if b then x + unit _ i else x - unit _ i

/-- The plain signed difference of a real cutoff in physical units. -/
def walkCubeCutoffDifference (b : Bool) (i : Fin 4) (φ : Fine → ℝ) (x : Fine) : ℂ :=
  (a0 S : ℂ)⁻¹ * ((φ (walkCubeShift b i x) : ℂ) - (φ x : ℂ))

/-- The signed transported shift used in the product identities. -/
def walkCubeShiftTransport (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (i : Fin 4) (f : Scalars) (x : Fine) : Mat :=
  Ad (U.val ⟨x, i, b⟩) (f (walkCubeShift b i x))

/-- The geometry and coefficients in clause (i). -/
def RetainedWalkCubeNeighbourhood (j : ℕ) (c : Tor (ellT S.L S.mT))
    (δ Ch : ℝ) (y y' : Bp S) : Prop :=
  (∀ p : Bp S, p.1 ∈ tcube S j c 0 →
    (∀ z, Blocks.dinf z p.1 ≤ 4 * K[p] →
      S.toDomSeq.sc p.1 ≤ S.toDomSeq.sc z + 1 ∧ S.toDomSeq.sc z ≤ S.toDomSeq.sc p.1 + 1 ∧
      S.dF p.1 (bc S.toDomSeq z) ≤ 17 * S.L) ∧
    (walkCubeNearBlocks p).card ≤ 3 * (8 * S.L + 2) ^ 4 ∧
    ∀ w ∈ walkCubeNearBlocks p, aB S w ≤ S.L * aB S p ∧
      (↑block[w] : Set Fine) ⊆ tcube S j c 1) ∧
  (∀ z, Blocks.dinf z y.1 ≤ 4 * K[y] → ∀ w ∈ walkCubeNearBlocks y',
    Real.exp (-(δ * S.dF (bc S.toDomSeq z) w.1)) ≤
      Real.exp (34 * S.L * δ) * Real.exp (-(δ * dB S y y')) ∧
    (S.L : ℝ) ^ S.toDomSeq.sc z ≤ S.L * aB S y) ∧
  sp S.L S.k j / S.L ≤ spacing[y] ∧ spacing[y] ≤ S.L * sp S.L S.k j ∧
  spacing[y'] ≤ (S.L : ℝ)^2 * spacing[y] ∧ (Ch / sM S j) * spacing[y] ≤ Ch

/-- The path estimates in the transport clause. -/
def RetainedWalkCubePathBounds (U V : Config N (SequenceAverages.N0 S))
    (j : ℕ) (c : Tor (ellT S.L S.mT)) (c_sf : ℝ) : Prop :=
  ∀ (s : Fine) (γ : List Bnd), IsPath s γ →
    (∀ b ∈ γ, b.site ∈ tcube S j c 5 ∧ b.plus ∈ tcube S j c 5) →
    ∀ Z : Mat,
      ‖Ad (U.hol γ) Z‖ ≤ Real.exp (18 * c_sf * (γ.length : ℝ) / (S.L : ℝ)^j) * ‖Z‖ ∧
      hs (Ad (U.hol γ) Z) ≤ Real.exp (18 * c_sf * (γ.length : ℝ) / (S.L : ℝ)^j) * hs Z ∧
      ((γ.length : ℝ) ≤ S.L * (S.L : ℝ)^j →
        ‖Ad (U.hol γ) Z‖ ≤ 2 * ‖Z‖ ∧ hs (Ad (U.hol γ) Z) ≤ 2 * hs Z) ∧
      ((γ.length : ℝ) ≤ 2 * S.L * (S.L : ℝ)^j →
        ‖Ad (U.hol γ) Z‖ ≤ 4 * ‖Z‖ ∧ hs (Ad (U.hol γ) Z) ≤ 4 * hs Z) ∧
      ((γ.length : ℝ) ≤ 4 * S.L * (S.L : ℝ)^j →
        ‖Ad (U.hol γ) Z‖ ≤ 16 * ‖Z‖ ∧ hs (Ad (U.hol γ) Z) ≤ 16 * hs Z) ∧
      ∀ i ≤ S.k, (γ.length : ℝ) ≤ (S.L : ℝ)^i → (S.L : ℝ)^i ≤ S.L * (S.L : ℝ)^j →
        ‖Ad (U.hol γ) Z - Ad (V.hol γ) Z‖ ≤ 4 * (γ.length : ℝ) / (S.L : ℝ)^i * ‖Z‖

/-- The transport and norm conversion clause. -/
def RetainedWalkCubeTransport (U V : Config N (SequenceAverages.N0 S))
    (j : ℕ) (c : Tor (ellT S.L S.mT)) (c_sf : ℝ) : Prop :=
  RetainedWalkCubePathBounds U V j c c_sf ∧
  ∀ (p : Bp S), p.1 ∈ tcube S j c 0 → ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
    ∀ {ι : Type} [Fintype ι] (f : ι → Scalars), (∀ i z, z ∉ walkCubeEnlargedBlock p → f i z = 0) →
    let i := S.toDomSeq.sc p.1
    holderNorm S.L i U β f ≤ spacing[p]^β * holderNorm S.L S.k V β f + 4 * ‖f‖ ∧
    holderNorm S.L i V β f ≤ holderNorm S.L i U β f + 4 * ‖f‖

/-- Product estimates for the cube cutoff and its translates. -/
def RetainedWalkCubeProducts (U V : Config N (SequenceAverages.N0 S))
    (j : ℕ) (h : Fine → ℝ) (Ch : ℝ) (y y' : Bp S) : Prop :=
  (∀ i ≤ S.k, sp S.L S.k i ≤ S.L * sp S.L S.k j →
    ∀ β : ℝ, 0 ≤ β → β ≤ 1 → ∀ w : Fine, walkCubeCutoffHolder i β (fun z => h (z + w)) ≤ Ch) ∧
  (∀ (W : Config N (SequenceAverages.N0 S)), W = U ∨ W = V →
    ∀ i ≤ S.k, sp S.L S.k i ≤ S.L * sp S.L S.k j →
    ∀ β : ℝ, 0 ≤ β → β ≤ 1 → ∀ (φ : Fine → ℝ) {ι : Type} [Fintype ι] (f : ι → Scalars),
      holderNorm S.L i W β (fun k => hmulL φ (f k)) ≤
        ‖φ‖ * holderNorm S.L i W β f + walkCubeCutoffHolder i β φ * ‖f‖) ∧
  ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
    (∀ (ζ : Fine → ℝ) (w : Fine), (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
      walkCubeCutoffHolder (S.toDomSeq.sc y.1) β (fun z => ζ z * h (z + w)) +
        ‖fun z => ζ z * h (z + w)‖ ≤
        (1 + Ch) * (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖)) ∧
    ∀ {ι : Type} [Fintype ι] (f : ι → Scalars), (∀ k z, z ∉ walkCubeEnlargedBlock y' → f k z = 0) →
      let i := S.toDomSeq.sc y'.1
      let H := holderNorm S.L i U β f
      holderNorm S.L i V β (fun k => hmulL h (f k)) + ‖fun k => hmulL h (f k)‖ ≤ H + (5 + Ch) * ‖f‖ ∧
        H + (5 + Ch) * ‖f‖ ≤ 6 * Ch * (H + ‖f‖)

/-- The signed product identities and the bound of the transported shift. -/
def RetainedWalkCubeLeibniz (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (c : Tor (ellT S.L S.mT)) : Prop :=
  ∀ b i (x : Fine) (φ : Fine → ℝ) (w : Scalars),
    let D := signedDiff b (a0 S : ℂ) U i
    D (hmulL φ w) x = (φ (walkCubeShift b i x) : ℂ) • D w x +
      walkCubeCutoffDifference b i φ x • w x ∧
    (φ x : ℂ) • D w x = D (hmulL φ w) x -
      walkCubeCutoffDifference b i φ x • walkCubeShiftTransport U b i w x ∧
    (x ∈ tcube S j c 1 →
      ‖walkCubeShiftTransport U b i w x‖ ≤ 2 * ‖w (walkCubeShift b i x)‖ ∧
      hs (walkCubeShiftTransport U b i w x) ≤ 2 * hs (w (walkCubeShift b i x)))

/-- The cutoff Hölder estimate from the two signed first differences. -/
def RetainedWalkCubeFirstDifferences (U : Config N (SequenceAverages.N0 S))
    (ΩD : Set (Tor (ellT S.L S.mT))) (j : ℕ) (c : Tor (ellT S.L S.mT)) : Prop :=
  ∀ (p : Bp S), p.1 ∈ tcube S j c 0 → ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
    ∀ (φ : Fine → ℝ) (f : Scalars) (t : ℝ), 0 ≤ t →
      (∀ z ∉ walkCubeEnlargedBlock p, φ z = 0) →
      (∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) →
      (∀ z, Blocks.dinf z p.1 ≤ 2 * K[p] → ‖f z‖ ≤ t) →
      (1 ≤ S.toDomSeq.sc p.1 → ∀ (b : Bool) i z, Blocks.dinf z p.1 ≤ 2 * K[p] →
        spacing[p] * ‖signedDiff b (a0 S : ℂ) U i f z‖ ≤ t) →
      holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => hmulL φ f) ≤
        3 * (walkCubeCutoffHolder (S.toDomSeq.sc p.1) β φ + ‖φ‖) * t

/-- The six walk-cube clauses with the local physical operators at the
same gauge frame as the small-field lemma. -/
def RetainedWalkCubeTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (c_sf δ Ch β ε B₀ Bβ B'₀ B'β : ℝ) : Prop :=
  let c := cubeC (S := S) hM hR (q := q)
  let T := cubeT hM hR hq hme heM
  let Ω := cubeSmallFieldDomain (S := S) hM hR hme heM (r := 0) hq ΩD
  let h := hWDir S hM hR hD q
  ∀ (y y' : Bp S), y.1 ∈ tcube S q.1 c 0 → y'.1 ∈ tcube S q.1 c 0 →
    RetainedWalkCubeNeighbourhood q.1 c δ Ch y y' ∧
    (∃ α α₁ : ℝ, 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ ≤ c_sf ∧
      SmallOn G S q.1 (tcube S q.1 c 9) U α α₁) ∧
    (∀ z ∈ tcube S q.1 c 3, bc T.toDomSeq z = bc S.toDomSeq z ∧
      T.toDomSeq.sc z = S.toDomSeq.sc z ∧ (T.ef z ∈ Ω ↔ S.ef z ∈ ΩD)) ∧
    (∀ z z' : Fine, S.dF z z' ≤ T.dF z z') ∧
    ∃ (B : Forms) (u : Fine → Matˣ), (∀ x, u x ∈ G.carrier) ∧
      (∀ i x, x ∈ tcube S q.1 c 5 → x + unit _ i ∈ tcube S q.1 c 5 →
        U i x = (cfgX B).gauge u i x) ∧
      let V : Config N (SequenceAverages.N0 T) := RelativeAverage.oneC.gauge u
      let X := AdF1 u B
      RetainedPropagatorConclusion (S := T) hG Ω V X δ β ε B₀ Bβ B'₀ B'β ∧
      CubeSmallFieldOperatorAgreement (S := T) hG (T.ef ⁻¹' Ω) U
        (AverageHolo.moveC V (truncD T (T.ef ⁻¹' Ω) X)) ∧
      RetainedWalkCubeTransport (S := S) U V q.1 c c_sf ∧
      RetainedWalkCubeProducts U V q.1 h Ch y y' ∧
      RetainedWalkCubeLeibniz U q.1 c ∧ RetainedWalkCubeFirstDifferences U ΩD q.1 c

omit [NeZero N] in
/-- Sites within four spacings of a determining point have the adjacent
scales and the manuscript's distance to their block centers. -/
theorem retained_walk_cube_near_scales
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (p : Bp S) (z : Fine) (hz : Blocks.dinf z p.1 ≤ 4 * K[p]) :
    S.toDomSeq.sc p.1 ≤ S.toDomSeq.sc z + 1 ∧ S.toDomSeq.sc z ≤ S.toDomSeq.sc p.1 + 1 ∧
      S.dF p.1 (bc S.toDomSeq z) ≤ 17 * S.L := by
  let i := S.toDomSeq.sc p.1
  have hL₃ : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hLp : (0 : ℝ) < S.L := by linarith
  have hPow : (0 : ℝ) < (S.L : ℝ)^i := pow_pos hLp _
  have hz' : (Blocks.dinf z p.1 : ℝ) ≤ 4 * (S.L : ℝ)^i := by exact_mod_cast hz
  have h₁ : i ≤ S.toDomSeq.sc z + 1 := by
    apply near_scale' S hRM
    rw [pow_succ]
    nlinarith only [hz', mul_nonneg (show (0 : ℝ) ≤ (S.L : ℝ) - 2 by linarith) hPow.le]
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)
  have h₂ : S.toDomSeq.sc z ≤ i + 1 := by
    apply S.sc_le_succ_of_near hRM1
    rw [Blocks.dinf_comm]
    apply hz'.trans
    apply mul_le_mul_of_nonneg_right _ hPow.le
    nlinarith only [hRM, hL₃, sq_nonneg ((S.L : ℝ) - 3)]
  have hSeparation : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    nlinarith only [hRM, hL₃,
      mul_nonneg hLp.le (show 0 ≤ 8 * (S.L : ℝ) - 5 by linarith)]
  have hNear := S.dF_le_near (c := 5) hSeparation p.1 z (by
    rw [Blocks.dinf_comm]
    linarith only [hz', hPow])
  have hLen : (Blocks.d1 p.1 z : ℝ) ≤ 16 * (S.L : ℝ)^i := by
    have h := d1_le_four_dinf S p.1 z
    rw [Blocks.dinf_comm] at h
    have h' : (Blocks.d1 p.1 z : ℝ) ≤ 4 * (Blocks.dinf z p.1 : ℝ) := by exact_mod_cast h
    linarith only [h', hz']
  have hScale : (S.L : ℝ)^i ≤ (S.L : ℝ) * (S.L : ℝ)^(i - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL (by omega)
  have hDist : S.dF p.1 z ≤ 16 * S.L := by
    refine hNear.trans ((div_le_iff₀ (pow_pos hLp (i - 1))).2 ?_)
    exact hLen.trans ((mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring))
  refine ⟨h₁, h₂, ?_⟩
  linarith only [S.dF_triangle p.1 z (bc S.toDomSeq z), hDist, dF_bc_le S z, hL₃]

omit [NeZero N] in
-- Compare volumes at a single scale before summing the three possible scales.
/-- Exact block count in the manuscript's four-spacing neighbourhood. -/
theorem retained_walk_cube_count
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (p : Bp S) :
    (walkCubeNearBlocks p).card ≤ 3 * (8 * S.L + 2)^4 := by
  classical
  let i := S.toDomSeq.sc p.1
  let A := Finset.Icc (i - 1) (i + 1)
  let B (j : ℕ) := (walkCubeNearBlocks p).filter fun w => S.toDomSeq.sc w.1 = j
  let tag (w : Bp S) : Sigma (fun _ : ℕ => Bp S) := ⟨S.toDomSeq.sc w.1, w⟩
  have hScale (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      i ≤ S.toDomSeq.sc w.1 + 1 ∧ S.toDomSeq.sc w.1 ≤ i + 1 := by
    obtain ⟨_, z, hz, hNear⟩ := Finset.mem_filter.mp hw
    have h := retained_walk_cube_near_scales hRM p z hNear
    rw [sc_of_mem_blk S w.2 hz] at h
    exact ⟨h.1, h.2.1⟩
  have hSub : (walkCubeNearBlocks p).image tag ⊆ A.sigma B := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hs := hScale w hw
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨by change i - 1 ≤ S.toDomSeq.sc w.1; omega, hs.2⟩,
        Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  have hInj : Function.Injective tag := by
    intro w v h
    exact congrArg (fun w : Sigma (fun _ : ℕ => Bp S) => w.2) h
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := by linarith
  have hLevel (j : ℕ) (hj : j ∈ A) : (B j).card ≤ (8 * S.L + 2)^4 := by
    let R := 4 * S.L ^ i + S.L ^ j
    have hBox : (B j).biUnion (fun w => block[w]) ⊆
        Finset.univ.filter fun z => Blocks.dinf z p.1 < R := by
      intro z hz
      obtain ⟨w, hw, hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hwb, hjw⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, t, ht, hp⟩ := Finset.mem_filter.mp hwb
      have h₁ := dinf_le_half S hz
      have h₂ := dinf_le_half S ht
      have h₃ := Blocks.dinf_triangle z w.1 t
      have h₄ := Blocks.dinf_triangle z t p.1
      rw [Blocks.dinf_comm w.1 t] at h₃
      rw [hjw] at h₁ h₂
      have hHalf := Blocks.two_half_add_one S.L_odd j
      change Blocks.dinf t p.1 ≤ 4 * S.L ^ i at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [R]; omega⟩
    have hDisj : (↑(B j) : Set (Bp S)).PairwiseDisjoint (fun w => block[w]) := by
      intro w _ w' _ hne
      refine Finset.disjoint_left.2 fun z hz hz' => hne (Subtype.ext ?_)
      rw [← bc_of_mem_blk S.toDomSeq w.2 hz, ← bc_of_mem_blk S.toDomSeq w'.2 hz']
    have hCard : ((B j).card : ℝ) * ((S.L : ℝ)^j)^4 ≤ (2 * R : ℝ)^4 := by
      calc
        _ = ∑ _w ∈ B j, ((S.L : ℝ)^j)^4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ w ∈ B j, ((block[w]).card : ℝ) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [card_Blk S w.2, (Finset.mem_filter.mp hw).2, Nat.mul_comm 4, pow_mul]
        _ = (((B j).biUnion fun w => block[w]).card : ℝ) := by
          rw [Finset.card_biUnion hDisj]
          push_cast
          rfl
        _ ≤ _ := (by exact_mod_cast Finset.card_le_card hBox :
          (((B j).biUnion fun w => block[w]).card : ℝ) ≤
            ((Finset.univ.filter fun z => Blocks.dinf z p.1 < R).card : ℝ)).trans (SFBounds.card_near p.1 R)
    have hWidth : (2 * R : ℝ) ≤ (8 * (S.L : ℝ) + 2) * (S.L : ℝ)^j := by
      have hj' : i ≤ j + 1 := by have := (Finset.mem_Icc.mp hj).1; omega
      have hSp := pow_le_pow_right₀ hL hj'
      rw [pow_succ'] at hSp
      dsimp only [R]
      push_cast
      linarith only [hSp]
    have hb := hCard.trans (pow_le_pow_left₀ (by positivity : 0 ≤ (2 * R : ℝ)) hWidth 4)
    rw [mul_pow] at hb
    exact_mod_cast (le_of_mul_le_mul_right hb (pow_pos (pow_pos hLp _) 4))
  rw [← Finset.card_image_of_injective (walkCubeNearBlocks p) hInj]
  refine (Finset.card_le_card hSub).trans ?_
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _j ∈ A, (8 * S.L + 2)^4 := Finset.sum_le_sum hLevel
    _ = A.card * (8 * S.L + 2)^4 := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [A]; rw [Nat.card_Icc]; omega)

omit [NeZero N] in
/-- Clause (i) for the uniform walk cube. -/
theorem retained_walk_cube_neighbourhood
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (hM₃ : 3 ≤ S.mM)
    {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    {δ Ch : ℝ} (hδ : 0 ≤ δ) (hCh : 0 ≤ Ch)
    (y y' : Bp S)
    (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hy' : y'.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) :
    RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y y' := by
  let L : ℝ := S.L
  let j : ℕ := q.1
  let c := cubeC hM hR (q := q)
  let a := sp S.L S.k j
  have hL₃ : 3 ≤ L := by dsimp only [L]; exact_mod_cast S.three_le_L
  have hL : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have ha : 0 < a := Lattices.sp_pos S.Lpos j
  have hs := sM_pos (S := S) j
  have hm : L^3 ≤ L ^ S.mM := pow_le_pow_right₀ hL hM₃
  have hML : (4 + L) * L ≤ L ^ S.mM := by
    apply le_trans _ hm
    nlinarith only [mul_nonneg (show 0 ≤ L - 3 by linarith)
      (show 0 ≤ L ^ 2 + 2 * L + 2 by positivity), hL₃]
  have hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hr : 12 * L ≤ (S.R : ℝ) := by dsimp only [L]; exact_mod_cast hR
    have hM' : L ≤ L ^ S.mM := by
      simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ S.mM by omega))
    have h := mul_le_mul hr hM' hLp.le (by positivity : 0 ≤ (S.R : ℝ))
    push_cast
    change 8 * L^2 ≤ (S.R : ℝ) * L^S.mM
    nlinarith only [h, sq_nonneg L]
  have hPow {i i' : ℕ} (h : i ≤ i' + 1) : L^i ≤ L * L^i' := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL h
  have hSpacing (p : Bp S) (hp : p.1 ∈ tcube S j c 0) :
      a / L ≤ spacing[p] ∧ spacing[p] ≤ L * a := by
    have hp' : dist (S.ef p.1) c ≤ 10 * sM S j := by
      change dist (S.ef p.1) c ≤ (((0 : ℕ) : ℝ) + 1) * sM S j at hp
      rw [Nat.cast_zero] at hp
      linarith
    have hlo := hPow (sc_ge_of_near hM hR hq hp')
    have hhi := hPow (sc_le_of_near hM hR hq hp')
    have hη : 0 ≤ a0 S := (a0_pos S).le
    change L^j ≤ L * L^(S.toDomSeq.sc p.1) at hlo
    change L^(S.toDomSeq.sc p.1) ≤ L * L^j at hhi
    rw [show a = a0 S * L^j from mul_comm _ _]
    change a0 S * L^j / L ≤ a0 S * L^(S.toDomSeq.sc p.1) ∧
      a0 S * L^(S.toDomSeq.sc p.1) ≤ L * (a0 S * L^j)
    constructor
    · apply (div_le_iff₀ hLp).mpr
      convert mul_le_mul_of_nonneg_left hlo hη using 1; ring
    · convert mul_le_mul_of_nonneg_left hhi hη using 1; ring
  have hscaleRoom : (4 + L) * (L * a) ≤ sM S j := by
    change _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * a
    push_cast
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hML ha.le
  refine ⟨?_, ?_, (hSpacing y hy).1, (hSpacing y hy).2, ?_, ?_⟩
  · intro p hp
    refine ⟨retained_walk_cube_near_scales hRM p, retained_walk_cube_count hRM p, ?_⟩
    intro w hw
    obtain ⟨_, t, ht, htp⟩ := Finset.mem_filter.mp hw
    have hNear := (retained_walk_cube_near_scales hRM p t htp).2.1
    rw [sc_of_mem_blk S w.2 ht] at hNear
    have hwscale : aB S w ≤ L * aB S p := hPow hNear
    refine ⟨hwscale, ?_⟩
    intro z hz
    have hz' := dinf_le_half S hz
    have ht' := dinf_le_half S ht
    have hzt := Blocks.dinf_triangle z w.1 t
    rw [Blocks.dinf_comm w.1 t] at hzt
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc w.1)
    have hside : Blocks.dinf z t ≤ S.L ^ S.toDomSeq.sc w.1 := by omega
    have hdist : (Blocks.dinf z p.1 : ℝ) ≤ (4 + L) * aB S p := by
      have h₁ : (Blocks.dinf z p.1 : ℝ) ≤ Blocks.dinf z t + Blocks.dinf t p.1 := by
        exact_mod_cast Blocks.dinf_triangle z t p.1
      have h₂ : (Blocks.dinf z t : ℝ) ≤ aB S w := by
        unfold aB
        exact_mod_cast hside
      have h₃ : (Blocks.dinf t p.1 : ℝ) ≤ 4 * aB S p := by
        unfold aB
        exact_mod_cast htp
      linarith only [h₁, h₂, h₃, hwscale]
    have hzdist : dist (S.ef z) (S.ef p.1) ≤ sM S j := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      have ht := mul_le_mul_of_nonneg_right hdist (a0_pos S).le
      change (Blocks.dinf z p.1 : ℝ) * a0 S ≤ _
      calc
        _ ≤ (4 + L) * spacing[p] := by convert ht using 1; ring
        _ ≤ (4 + L) * (L * a) := mul_le_mul_of_nonneg_left (hSpacing p hp).2 (by positivity)
        _ ≤ _ := hscaleRoom
    change dist (S.ef p.1) c ≤ (((0 : ℕ) : ℝ) + 1) * sM S j at hp
    rw [Nat.cast_zero] at hp
    change dist (S.ef z) c ≤ (((1 : ℕ) : ℝ) + 1) * sM S j
    rw [Nat.cast_one]
    linarith only [hp, hzdist, dist_triangle (S.ef z) (S.ef p.1) c]
  · intro z hz w hw
    obtain ⟨_, t, ht, htp⟩ := Finset.mem_filter.mp hw
    have hzD := retained_walk_cube_near_scales hRM y z hz
    have htD := (retained_walk_cube_near_scales hRM y' t htp).2.2
    rw [bc_of_mem_blk S.toDomSeq w.2 ht] at htD
    have h₁ := S.dF_triangle y.1 (bc S.toDomSeq z) y'.1
    have h₂ := S.dF_triangle (bc S.toDomSeq z) w.1 y'.1
    rw [S.dF_comm w.1 y'.1] at h₂
    have htri : dB S y y' ≤ S.dF (bc S.toDomSeq z) w.1 + 34 * L := by
      change S.dF y.1 y'.1 ≤ _
      linarith only [h₁, h₂, hzD.2.2, htD]
    refine ⟨?_, hPow hzD.2.1⟩
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left htri hδ
    change -(δ * S.dF (bc S.toDomSeq z) w.1) ≤ 34 * L * δ + -(δ * dB S y y')
    linarith only [h]
  · have hlo := (div_le_iff₀ hLp).mp (hSpacing y hy).1
    have h := mul_le_mul_of_nonneg_left hlo hLp.le
    have h' := (hSpacing y' hy').2
    change spacing[y'] ≤ L^2 * spacing[y]
    linarith only [h, h']
  · have hyRoom : spacing[y] ≤ sM S j := (hSpacing y hy).2.trans (by
      apply le_trans _ hscaleRoom
      nlinarith only [mul_nonneg (show 0 ≤ 3 + L by positivity) (show 0 ≤ L * a by positivity)])
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left hyRoom hCh

omit [NeZero N] in
private theorem walkCube_ad_exp_bounds (A Z : Mat) :
    ‖Ad (expU A) Z‖ ≤ Real.exp (2 * ‖A‖) * ‖Z‖ ∧
    hs (Ad (expU A) Z) ≤ Real.exp (2 * ‖A‖) * hs Z ∧
    ‖Ad (expU A) Z - Z‖ ≤ (Real.exp (2 * ‖A‖) - 1) * ‖Z‖ := by
  let W : Mat := exp A
  let Wi : Mat := exp (-A)
  have hW : ‖W‖ ≤ Real.exp ‖A‖ := RegularAverages.norm_exp_le' A
  have hWi : ‖Wi‖ ≤ Real.exp ‖A‖ := by
    simpa only [Wi, norm_neg] using RegularAverages.norm_exp_le' (-A)
  have hDiff (X : Mat) : ‖exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
    have h := norm_add_le (exp X - 1 - X) X
    rw [sub_add_cancel] at h
    linarith only [h, RegularAverages.norm_exp_sub_lin_le X]
  have hAd : Ad (expU A) Z = W * Z * Wi := by
    rw [Ad, expU_val, expU_inv_val]
  have hE : Real.exp (2 * ‖A‖) = Real.exp ‖A‖ * Real.exp ‖A‖ := by
    rw [two_mul, Real.exp_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hAd, hE]
    calc
      _ ≤ (‖W‖ * ‖Z‖) * ‖Wi‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right hW (norm_nonneg Z)
        calc
          _ ≤ (Real.exp ‖A‖ * ‖Z‖) * Real.exp ‖A‖ :=
            mul_le_mul h₁ hWi (norm_nonneg _) (by positivity)
          _ = _ := by ring
  · rw [hAd, hE]
    calc
      _ ≤ (‖W‖ * hs Z) * ‖Wi‖ := (hs_mul_le_hs_mul_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hs_mul_le_opNorm_mul_hs _ _) (norm_nonneg _))
      _ ≤ (Real.exp ‖A‖ * hs Z) * Real.exp ‖A‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hW (hs_nonneg Z)) hWi (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (hs_nonneg _))
      _ = _ := by ring
  · rw [hAd, hE, show W * Z * Wi - Z = (W - 1) * Z * Wi + Z * (Wi - 1) by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel]
    have hw : ‖W - 1‖ ≤ Real.exp ‖A‖ - 1 := hDiff A
    have hwi : ‖Wi - 1‖ ≤ Real.exp ‖A‖ - 1 := by
      simpa only [Wi, norm_neg] using hDiff (-A)
    have hx := (norm_mul_le ((W - 1) * Z) Wi).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le (W - 1) Z) (norm_nonneg Wi))
    have hy := norm_mul_le Z (Wi - 1)
    have hE₀ : 0 ≤ Real.exp ‖A‖ - 1 := (norm_nonneg _).trans hw
    calc
      _ ≤ ((Real.exp ‖A‖ - 1) * ‖Z‖) * Real.exp ‖A‖ +
          ‖Z‖ * (Real.exp ‖A‖ - 1) := (norm_add_le _ _).trans (add_le_add
        (hx.trans (mul_le_mul (mul_le_mul_of_nonneg_right hw (norm_nonneg Z)) hWi
          (norm_nonneg Wi) (mul_nonneg hE₀ (norm_nonneg Z))))
        (hy.trans (mul_le_mul_of_nonneg_left hwi (norm_nonneg Z))))
      _ = _ := by ring

omit [NeZero N] in
private theorem walkCube_chart_path_bounds (B : Forms) {t : ℝ} (ht : 0 ≤ t)
    (γ : List Bnd) (hγ : ∀ b ∈ γ, ‖bondA B b‖ ≤ t) (Z : Mat) :
    ‖Ad ((cfgX B).hol γ) Z‖ ≤ Real.exp (2 * t * γ.length) * ‖Z‖ ∧
    hs (Ad ((cfgX B).hol γ) Z) ≤ Real.exp (2 * t * γ.length) * hs Z ∧
    ‖Ad ((cfgX B).hol γ) Z - Z‖ ≤ (Real.exp (2 * t * γ.length) - 1) * ‖Z‖ := by
  have hbond (b : Bnd) (hb : ‖bondA B b‖ ≤ t) (W : Mat) :
      ‖Ad ((cfgX B).val b) W‖ ≤ Real.exp (2 * t) * ‖W‖ ∧
      hs (Ad ((cfgX B).val b) W) ≤ Real.exp (2 * t) * hs W ∧
      ‖Ad ((cfgX B).val b) W - W‖ ≤ (Real.exp (2 * t) - 1) * ‖W‖ := by
    obtain ⟨x, i, b⟩ := b
    let A := if b then Complex.I • B i x else -(Complex.I • B i (x - unit _ i))
    have hA : ‖A‖ ≤ t := by
      cases b <;> simpa [A, bondA, norm_smul] using hb
    have hval : (cfgX B).val ⟨x,i,b⟩ = expU A := by
      cases b <;> simp [A, Config.val, cfgX, expU_inv]
    have hexp := Real.exp_le_exp.mpr (by linarith only [hA] : 2 * ‖A‖ ≤ 2 * t)
    rw [hval]
    obtain ⟨h₁, h₂, h₃⟩ := walkCube_ad_exp_bounds A W
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg W)),
      h₂.trans (mul_le_mul_of_nonneg_right hexp (hs_nonneg W)),
      h₃.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hexp _) (norm_nonneg W))⟩
  induction γ generalizing Z with
  | nil => simp [Config.hol, Ad_one]
  | cons b γ ih =>
    have hb := hγ b List.mem_cons_self
    let Y := Ad ((cfgX B).hol γ) Z
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun b hb => hγ b (List.mem_cons_of_mem _ hb)) Z
    obtain ⟨g₁, g₂, g₃⟩ := hbond b hb Y
    have hexp : Real.exp (2 * t * ((b :: γ).length : ℝ)) =
        Real.exp (2 * t) * Real.exp (2 * t * γ.length) := by
      rw [← Real.exp_add, List.length_cons, Nat.cast_succ]
      congr 1
      ring
    rw [hexp, hol_cons, Ad_mul]
    refine ⟨g₁.trans ?_, g₂.trans ?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
    · have hE₀ : 0 ≤ Real.exp (2 * t) - 1 := by
        rw [sub_nonneg, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by positivity)
      exact (norm_sub_le_norm_sub_add_norm_sub _ Y _).trans ((add_le_add
        (g₃.trans (mul_le_mul_of_nonneg_left h₁ hE₀)) h₃).trans_eq (by ring))

omit [NeZero N] in
/-- Path transport in the small field chart, with its unitary reference. -/
theorem retained_walk_cube_path_bounds {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 S)}
    {j : ℕ} {c : Tor (ellT S.L S.mT)} {c_sf : ℝ}
    (hc : 0 ≤ c_sf) (hc' : c_sf ≤ 1 / (32 * (S.L : ℝ)))
    (B : Forms) (u : Fine → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (hChart : ∀ i x, x ∈ tcube S j c 5 → x + unit _ i ∈ tcube S j c 5 →
      U i x = (cfgX B).gauge u i x ∧ (S.L : ℝ)^j * ‖B i x‖ ≤ 9 * c_sf) :
    RetainedWalkCubePathBounds U (RelativeAverage.oneC.gauge u) j c c_sf := by
  intro s γ hp hγ Z
  let L : ℝ := S.L
  let Q := L^j
  let t := 9 * c_sf / Q
  let m : ℝ := γ.length
  let V : Config N (SequenceAverages.N0 S) := RelativeAverage.oneC.gauge u
  let z := LatticePaths.endpt s γ
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hQ : 0 < Q := pow_pos hL _
  have ht : 0 ≤ t := div_nonneg (by positivity) hQ.le
  have hval (b : Bnd) (hb : b ∈ γ) :
      U.val b = ((cfgX B).gauge u).val b ∧ ‖bondA B b‖ ≤ t := by
    obtain ⟨hs, he⟩ := hγ b hb
    obtain ⟨x, i, bd⟩ := b
    cases bd
    · change x ∈ tcube S j c 5 at hs
      change x - unit _ i ∈ tcube S j c 5 at he
      obtain ⟨hg, hn⟩ := hChart i (x - unit _ i) he (by rwa [sub_add_cancel])
      refine ⟨?_, (le_div_iff₀ hQ).mpr ?_⟩
      · simp only [Config.val, Bool.false_eq_true, ite_false, hg]
      · simpa only [bondA, Bool.false_eq_true, ite_false, mul_comm] using hn
    · obtain ⟨hg, hn⟩ := hChart i x hs he
      refine ⟨hg, (le_div_iff₀ hQ).mpr ?_⟩
      change ‖B i x‖ * Q ≤ 9 * c_sf
      rwa [mul_comm]
  have hU : U.hol γ = u s * (cfgX B).hol γ * (u z)⁻¹ := by
    rw [StraightExtension.hol_congr_of γ (fun b hb => (hval b hb).1),
      RegularAverages.hol_gauge _ u γ s (isPath_chain hp)]
  have hV : V.hol γ = u s * (u z)⁻¹ := by
    change (RelativeAverage.oneC.gauge u).hol γ = _
    rw [RegularAverages.hol_gauge _ u γ s (isPath_chain hp)]
    change u s * (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)).hol γ * (u z)⁻¹ = _
    rw [SFBounds.hol_triv, mul_one]
  let W := Ad (u z)⁻¹ Z
  have hWu := G.carrier.inv_mem (hu z)
  have hW : ‖W‖ = ‖Z‖ := normLike_opNorm.ad_unitary _ (G.unitary _ hWu) _
  have hWhs : hs W = hs Z := normLike_hs.ad_unitary _ (G.unitary _ hWu) _
  obtain ⟨h₁, h₂, h₃⟩ := walkCube_chart_path_bounds B ht γ (fun b hb => (hval b hb).2) W
  rw [hW] at h₁ h₃
  rw [hWhs] at h₂
  have hOp : ‖Ad (U.hol γ) Z‖ ≤ Real.exp (2 * t * m) * ‖Z‖ := by
    rw [hU, Ad_mul, Ad_mul, normLike_opNorm.ad_unitary _ (G.unitary _ (hu s))]
    exact h₁
  have hHs : hs (Ad (U.hol γ) Z) ≤ Real.exp (2 * t * m) * hs Z := by
    rw [hU, Ad_mul, Ad_mul, normLike_hs.ad_unitary _ (G.unitary _ (hu s))]
    exact h₂
  have hDiff : ‖Ad (U.hol γ) Z - Ad (V.hol γ) Z‖ ≤ (Real.exp (2 * t * m) - 1) * ‖Z‖ := by
    rw [hU, hV, Ad_mul, Ad_mul, Ad_mul, ← Ad_sub,
      normLike_opNorm.ad_unitary _ (G.unitary _ (hu s))]
    exact h₃
  have h32 := (le_div_iff₀ (show 0 < 32 * L by positivity)).1 hc'
  have htBig : 2 * t * (L * Q) ≤ 9 / 16 := by
    have h : 2 * t * (L * Q) = 18 * (c_sf * L) := by dsimp only [t]; field_simp; ring
    rw [h]
    linarith only [h32]
  have hExp (n : ℕ) (hm : m ≤ n * (L * Q)) : Real.exp (2 * t * m) ≤ 2^n := by
    have h₀ : Real.exp (9 / 16) ≤ (2 : ℝ) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      linarith only [Real.log_two_gt_d9]
    calc
      _ ≤ Real.exp ((n : ℝ) * (9 / 16)) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ 2 * t * (n * (L * Q)) := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = n * (2 * t * (L * Q)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htBig (Nat.cast_nonneg _)
      _ = Real.exp (9 / 16) ^ n := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h₀ n
  have hDecay : 2 * t * m = 18 * c_sf * (γ.length : ℝ) / (S.L : ℝ)^j := by
    dsimp only [t, Q, L, m]
    ring
  refine ⟨hDecay ▸ hOp, hDecay ▸ hHs, ?_, ?_, ?_, ?_⟩
  · intro hm
    have he := hExp 1 (by simpa only [Nat.cast_one, one_mul] using hm)
    simp only [pow_one] at he
    exact ⟨hOp.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
      hHs.trans (mul_le_mul_of_nonneg_right he (hs_nonneg _))⟩
  · intro hm
    have he := hExp 2 (by push_cast; simpa only [mul_assoc] using hm)
    norm_num at he
    exact ⟨hOp.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
      hHs.trans (mul_le_mul_of_nonneg_right he (hs_nonneg _))⟩
  · intro hm
    have he := hExp 4 (by push_cast; simpa only [mul_assoc] using hm)
    norm_num at he
    exact ⟨hOp.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
      hHs.trans (mul_le_mul_of_nonneg_right he (hs_nonneg _))⟩
  · intro i _ hm hscale
    let K := L^i
    have hK : 0 < K := pow_pos hL _
    have h₀ : 0 ≤ 2 * t * m := by positivity
    have h₁ : 2 * t * m ≤ 9 / 16 :=
      (mul_le_mul_of_nonneg_left (hm.trans hscale) (by positivity)).trans htBig
    have h₂ := GroupMean.exp_small_le h₀ (h₁.trans (by norm_num))
    have h₃ : 2 * t * K ≤ 9 / 16 := (mul_le_mul_of_nonneg_left hscale (by positivity)).trans htBig
    have h₄ := mul_le_mul_of_nonneg_right h₃ (div_nonneg (Nat.cast_nonneg γ.length) hK.le)
    have he : 2 * t * K * (m / K) = 2 * t * m := by field_simp
    change 2 * t * K * (m / K) ≤ _ at h₄
    rw [he] at h₄
    have h₅ : 0 ≤ m / K := div_nonneg (Nat.cast_nonneg _) hK.le
    have hb : Real.exp (2 * t * m) - 1 ≤ 4 * m / K := by
      rw [mul_div_assoc]
      linarith only [h₂, h₄, h₅]
    exact hDiff.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

omit [NeZero N] in
/-- A site in the four-spacing neighbourhood belongs to the enlarged cube. -/
theorem walkCube_near_region
    {j : ℕ} {c : Tor (ellT S.L S.mT)} {δ Ch : ℝ} {y y' : Bp S}
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y y') (p : Bp S) (hp : p.1 ∈ tcube S j c 0)
    {z : Fine} (hz : Blocks.dinf z p.1 ≤ 4 * K[p]) : z ∈ tcube S j c 1 := by
  let w : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  have hw : w ∈ walkCubeNearBlocks p := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨z, mem_blk_bc S z, hz⟩⟩
  exact ((hNear.1 p hp).2.2 w hw).2 (mem_blk_bc S z)

omit [NeZero N] in
private theorem walkCube_shortest_near
    {p : Bp S} {x x' : Fine} {γ : List Bnd} (hγ : IsShortest x x' γ)
    (hd : Blocks.d1 x x' ≤ K[p]) (hSupport : x ∈ walkCubeEnlargedBlock p ∨ x' ∈ walkCubeEnlargedBlock p) :
    ∀ b ∈ γ, Blocks.dinf b.site p.1 ≤ 2 * K[p] ∧ Blocks.dinf b.plus p.1 ≤ 2 * K[p] := by
  have hEnd (z : Fine) (he : Blocks.d1 x z + Blocks.d1 z x' = Blocks.d1 x x') :
      Blocks.dinf z p.1 ≤ 2 * K[p] := by
    rcases hSupport with hx | hx'
    · have h₁ := Blocks.dinf_triangle z x p.1
      have h₂ := Blocks.dinf_le_d1 z x
      rw [Transports.d1_comm z x] at h₂
      change Blocks.dinf x p.1 < K[p] at hx
      omega
    · have h₁ := Blocks.dinf_triangle z x' p.1
      have h₂ := Blocks.dinf_le_d1 z x'
      change Blocks.dinf x' p.1 < K[p] at hx'
      omega
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := between_of_shortest hγ b hb
  exact ⟨hEnd b.site hb₁, hEnd b.plus hb₂⟩

omit [NeZero N] in
-- Resolve the two Hölder seminorms for a general finite component type.
/-- Hölder conversion in the small field chart with the exact additive error. -/
theorem retained_walk_cube_transport
    {U V : Config N (SequenceAverages.N0 S)} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {c_sf δ Ch : ℝ} (hPath : RetainedWalkCubePathBounds U V j c c_sf)
    (hNear : ∀ p : Bp S, p.1 ∈ tcube S j c 0 → RetainedWalkCubeNeighbourhood j c δ Ch p p) :
    RetainedWalkCubeTransport U V j c c_sf := by
  refine ⟨hPath, ?_⟩
  intro p hp β hβ hβ₁ ι _ f hf
  let i := S.toDomSeq.sc p.1
  let K : ℝ := (S.L : ℝ)^i
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hK : 0 < K := pow_pos hL i
  have hi : i ≤ S.k := S.toDomSeq.sc_le _
  have hSpacing := (hNear p hp).2.2.2.1
  have hscale : K ≤ (S.L : ℝ) * (S.L : ℝ)^j := by
    change a0 S * K ≤ (S.L : ℝ) * ((S.L : ℝ)^j * a0 S) at hSpacing
    apply le_of_mul_le_mul_right _ (a0_pos S)
    convert hSpacing using 1 <;> ring
  have hDiff (k : ι) (x x' : Fine) (γ : List Bnd) (hne : x ≠ x')
      (hd : Blocks.d1 x x' ≤ K[p]) (hγ : IsShortest x x' γ) :
      ‖Ad (U.hol γ) (f k x') - Ad (V.hol γ) (f k x')‖ ≤
        ((Blocks.d1 x x' : ℝ) / K)^β * (4 * ‖f‖) := by
    let r := (Blocks.d1 x x' : ℝ) / K
    have hr : 0 < r := div_pos (by exact_mod_cast d1_pos hne) hK
    have hr₁ : r ≤ 1 := (div_le_one hK).mpr (by dsimp only [K, i]; exact_mod_cast hd)
    have hrβ : r ≤ r^β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr₁ hβ₁
    by_cases hx' : x' ∈ walkCubeEnlargedBlock p
    · have hPathIn (b : Bnd) (hb : b ∈ γ) : b.site ∈ tcube S j c 5 ∧ b.plus ∈ tcube S j c 5 := by
        obtain ⟨hbs, hbe⟩ := walkCube_shortest_near hγ hd (Or.inr hx') b hb
        have hmem {z : Fine} (hz : Blocks.dinf z p.1 ≤ 2 * K[p]) : z ∈ tcube S j c 5 :=
          tcube_mono S j c (by decide : 1 ≤ 5)
            (walkCube_near_region (hNear p hp) p hp (hz.trans (by omega)))
        exact ⟨hmem hbs, hmem hbe⟩
      have hLen : (γ.length : ℝ) ≤ K := by
        rw [hγ.2.2]
        dsimp only [K, i]
        exact_mod_cast hd
      have h := (hPath x γ hγ.1 hPathIn (f k x')).2.2.2.2.2 i hi hLen hscale
      rw [hγ.2.2] at h
      refine h.trans ?_
      have hF : ‖f k x'‖ ≤ ‖f‖ := (norm_le_pi_norm (f k) x').trans (norm_le_pi_norm f k)
      have h' := mul_le_mul (mul_le_mul_of_nonneg_left hrβ (by norm_num : (0 : ℝ) ≤ 4))
        hF (norm_nonneg _) (by positivity : 0 ≤ 4 * r^β)
      convert h' using 1 <;> dsimp only [r, K, i] <;> ring
    · rw [hf k x' hx']
      simp only [Ad, mul_zero, zero_mul, sub_self, norm_zero]
      positivity
  have hCmp (A B : Config N (SequenceAverages.N0 S))
      (hAB : ∀ k x x' γ, x ≠ x' → Blocks.d1 x x' ≤ K[p] → IsShortest x x' γ →
        ‖Ad (A.hol γ) (f k x') - Ad (B.hol γ) (f k x')‖ ≤
          ((Blocks.d1 x x' : ℝ) / K)^β * (4 * ‖f‖)) :
      holderNorm S.L i A β f ≤ holderNorm S.L i B β f + 4 * ‖f‖ := by
    refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg (by positivity))).mpr ?_
    intro k x x' γ hne hd hγ
    rw [term_le_iff hne S.Lpos]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad (B.hol γ) (f k x')) _).trans ?_
    rw [mul_add]
    have hBase := norm_sub_le_holderNorm (L := S.L) (j := i) (U := B) (β := β)
      (f := f) S.Lpos k hne hd hγ
    have hError := hAB k x x' γ hne hd hγ
    exact (add_le_add hError hBase).trans_eq (add_comm _ _)
  have hUV := hCmp U V hDiff
  have hVU := hCmp V U (fun k x x' γ hne hd hγ => by
    rw [norm_sub_rev]
    exact hDiff k x x' γ hne hd hγ)
  have hV := holderNorm_scale_le S.Lpos hi V hβ f
  have hA : (S.L : ℝ)^i / (S.L : ℝ)^S.k = spacing[p] := by
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  rw [hA] at hV
  exact ⟨hUV.trans (add_le_add hV le_rfl), hVU⟩

end

end CoreLean.WalkLocal
