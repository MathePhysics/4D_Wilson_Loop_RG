module

public import CoreLean.RetainedGaugeAdmissibilityRemainder
public import CoreLean.RetainedInteriorStraddling
public import CoreLean.SFConstraintComp
public import CoreLean.PairQuadraticProbe

@[expose] public section

/-! The constraint field evaluated on the data of the Landau representative. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  PairConcrete RelativeAverage BlockPaths LatticePaths AxialReference RetainedInteriorStraddling
  LevelsBridge AxialStraightLattice SFBounds BlockFormDirichlet.LayerBump WalkLocal RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => fun W : GLN => LogM (W : Mat)

/-- The representative's accumulated multiplier on a coarse endpoint. -/
def representativeEndpointFactor (S : SeqDom) (U₀ W : Cfg[S]) (u : Fine[S] → GLN)
    (j : ℕ) (p : Tor (ellT S.L S.mT)) : GLN :=
  u (crd S 0 p) * (admissibleFactorData S .mean U₀ W j).2 (crd S j p)

/-- The endpoint-normalised quotient on a positive layer bond. -/
def constraintDataQuotient (S : SeqDom) (V V₀ : LBond S → GLN) (c : LBond S) : GLN :=
  (constraintFactor S .mean V V₀ c.scale c.val.2.1)⁻¹ * V c *
    constraintFactor S .mean V V₀ c.scale (S.bend c.scale c.val.2.1 c.val.2.2) * (V₀ c)⁻¹

/-- The same quotient for the data of two configurations. -/
def layerConstraintQuotient (S : SeqDom) (U₀ W : Cfg[S]) (c : LBond S) : GLN :=
  constraintDataQuotient S (layerData S W) (layerData S U₀) c

/-- The exponential identity of the representative and its logarithmic consequence. -/
def LayerConstraintIdentityAt (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (u : Fine[S] → GLN) (c : LBond S) : Prop :=
  let W := (AverageHolo.moveC U₀ (aC S • A)).gauge u
  expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U₀ A c)) =
    layerConstraintQuotient S U₀ W c ∧
  (‖(c.ac : ℂ) • relativeAverage S U₀ A c‖ < Real.log 2 →
    relativeAverage S U₀ A c =
      constraintField S .mean (layerData S W) (layerData S U₀) c)

theorem layerConstraint_of_exponential (S : SeqDom) (U₀ W : Cfg[S]) (A : Forms[S])
    (c : LBond S)
    (hEq : expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U₀ A c)) =
      layerConstraintQuotient S U₀ W c)
    (hSmall : ‖(c.ac : ℂ) • relativeAverage S U₀ A c‖ < Real.log 2) :
    relativeAverage S U₀ A c =
      constraintField S .mean (layerData S W) (layerData S U₀) c := by
  have hZ : ‖Complex.I • ((c.ac : ℂ) • relativeAverage S U₀ A c)‖ < Real.log 2 := by
    simpa [norm_smul] using hSmall
  have hScale : Complex.I * (c.ac : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr c.ac_pos.ne')
  change relativeAverage S U₀ A c =
    (Complex.I * (c.ac : ℂ))⁻¹ • LogM (layerConstraintQuotient S U₀ W c : Mat)
  rw [← hEq, expU_val, LogM_exp hZ, smul_smul Complex.I (c.ac : ℂ), smul_smul,
    inv_mul_cancel₀ hScale, one_smul]

/-- An endpoint in its own layer has identity multiplier by the averaged axial identity. -/
theorem representativeEndpointFactor_one (S : SeqDom) (U₀ W : Cfg[S]) (u : Fine[S] → GLN)
    (hAdm : Admissible S .mean U₀ u) (hAx : InAxialGauge S .mean U₀ (W.gauge u))
    (hDomain : ∀ y, AdmissibilityBlockDomain S U₀ W u y)
    {j : ℕ} (hj : j ≤ S.k) {p : Tor (ellT S.L S.mT)} (hp : p ∈ S.Γ j) :
    representativeEndpointFactor S U₀ W u j p = 1 := by
  let y : BPt S := ⟨(j, p), hj, hp⟩
  have h := averagedGauge_eq_siteFactor S .mean U₀ W u y hAx (hDomain y)
  have hy := hAdm y
  rw [hy, ups_crd S hj hp.1.2] at h
  exact h.symm

private lemma representativeEndpointFactor_coord (S : SeqDom) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    representativeEndpointFactor S U₀ W u j (levelPoint S j x) =
      u (SFCov.ups (hS S) S.mT S.k j x) * (admissibleFactorData S .mean U₀ W j).2 x := by
  unfold representativeEndpointFactor
  rw [← ups_crd S hj (levelPoint_mem_lattice S hj x), levelCoordinates S hj x]

private lemma representativeAverage_at_level (S : SeqDom) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (x : Level[S,j]) :
    averaged S (W.gauge u) j μ x =
      representativeEndpointFactor S U₀ W u j (levelPoint S j x) *
        (admissibleFactorData S .mean U₀ W j).1 μ x *
      (representativeEndpointFactor S U₀ W u j (levelPoint S j (x + unit _ μ)))⁻¹ := by
  have he : averaged S (W.gauge u) j =
      (averaged S W j).gauge (u ∘ SFCov.ups (hS S) S.mT S.k j) :=
    SFCov.Mpow_gauge _ _ _ W u j hj
  rw [he, averaged_eq_gauge_factorData S .mean U₀ W j hj,
    representativeEndpointFactor_coord S U₀ W u hj x,
    representativeEndpointFactor_coord S U₀ W u hj (x + unit _ μ)]
  simp only [Config.gauge, Function.comp_apply]
  group

/-- The exterior endpoint's child block belongs wholly to the preceding layer. -/
theorem constraintExterior_child_layer (S : SeqDom) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {n : ℕ} (hn : n < S.k) {p q : Tor (ellT S.L S.mT)}
    (hp : p ∈ S.TL (n + 1)) (hOut : p ∉ S.Ω (n + 1))
    (hIn : q ∈ S.Ω (n + 1)) (hNear : dist p q ≤ sp S.L S.k (n + 1)) :
    let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
    ∀ x : Level[S,n], Bm z (hS S) x → levelPoint S n x ∈ S.Γ n := by
  intro z x hx
  let y := crd S (n + 1) p
  let d := rep z (hS S) x
  have hy : levelPoint S (n + 1) y = p := levelPoint_crd S hn.succ_le hp
  have hd : InM (hS S) d := hx
  have hxEq : ofs z d = x := StraightExtension.ofs_rep _ _ _
  have hCell := child_mem_parent_cell S hn y d hd
  change levelPoint S n (ofs z d) ∈ Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) y) at hCell
  rw [hxEq, hy] at hCell
  have hCellDist : dist (levelPoint S n x) p ≤ sp S.L S.k (n + 1) / 2 := by
    simpa only [Δ, mem_cell, dist_eq_norm] using hCell
  have hh := (dist_triangle (levelPoint S n x) p q).trans (add_le_add hCellDist hNear)
  have hh' : dist (levelPoint S n x) q ≤ 3 / 2 * sp S.L S.k (n + 1) := by linarith
  have hxIn := S.layer_bonds_i_two hRM hn.succ_le hIn hh'
  obtain ⟨r, hr⟩ := offP_surj (hS S) hd
  have hxOut := exterior_child S hn y (by rwa [hy]) r
  change levelPoint S n (ofs z (offP (hS S) r)) ∉ S.Ω (n + 1) at hxOut
  rw [hr, hxEq] at hxOut
  exact ⟨⟨hxIn, levelPoint_mem_lattice S hn.le x⟩, hxOut⟩

/-- For an exterior endpoint the block mean uses the preceding layer data, which agree
on this block with the representative's normalised field. -/
theorem representativeEndpointFactor_eq_exterior (S : SeqDom) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hAdm : Admissible S .mean U₀ u) (hAx : InAxialGauge S .mean U₀ (W.gauge u))
    (hDomain : ∀ y, AdmissibilityBlockDomain S U₀ W u y)
    {n : ℕ} (hn : n < S.k) (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    {p q : Tor (ellT S.L S.mT)} (hp : p ∈ S.TL (n + 1))
    (hOut : p ∉ S.Ω (n + 1)) (hIn : q ∈ S.Ω (n + 1)) (hNear : dist p q ≤ sp S.L S.k (n + 1)) :
    representativeEndpointFactor S U₀ W u (n + 1) p =
      constraintFactor S .mean (layerData S (W.gauge u)) (layerData S U₀) (n + 1) p := by
  classical
  let y := crd S (n + 1) p
  let z := up (hS S) S.mT S.k n y
  let F := (admissibleFactorData S .mean U₀ W n).1
  let V := layerData S (W.gauge u)
  let V₀ := layerData S U₀
  have hy : levelPoint S (n + 1) y = p := levelPoint_crd S hn.succ_le hp
  have hz : levelPoint S n z = p := (levelPoint_up S hn y).trans hy
  have hChild : ∀ x : Level[S,n], Bm z (hS S) x → levelPoint S n x ∈ S.Γ n :=
    constraintExterior_child_layer S hRM hn hp hOut hIn hNear
  have hBm : Bm z (hS S) z := by
    have h := bm_ofs (y := z) hSize (inM_zero (hS S))
    simpa only [ofs_zero] using h
  have hPrev : p ∈ S.Γ n := hz ▸ hChild z hBm
  have hCenter : u (crd S 0 p) * (admissibleFactorData S .mean U₀ W n).2 z = 1 := by
    have h := representativeEndpointFactor_one S U₀ W u hAdm hAx hDomain hn.le hPrev
    change u (crd S 0 p) * (admissibleFactorData S .mean U₀ W n).2 (crd S n p) = 1 at h
    rw [← hz, levelCoordinates S hn.le z] at h
    rw [hz] at h
    exact h
  have hAgreement (μ : Fin 4) (x : Level[S,n])
      (hx : Bm z (hS S) x) (hx' : Bm z (hS S) (x + unit _ μ)) :
      layerConfig S V n μ x = F μ x ∧
        layerConfig S V₀ n μ x = averaged S U₀ n μ x := by
    have h₁ := hChild x hx
    have h₂ := hChild (x + unit _ μ) hx'
    have hLayer : IsLayerBond S (n, levelPoint S n x, μ) := by
      change n ≤ S.k ∧ levelPoint S n x ∈ S.TL n ∧
        (levelPoint S n x ∈ S.Ω n ∨ levelPoint S n x + SequenceIndex.step S n μ ∈ S.Ω n) ∧
        levelPoint S n x ∉ S.Ω (n + 1) ∧ levelPoint S n x + SequenceIndex.step S n μ ∉ S.Ω (n + 1)
      rw [← levelPoint_step S hn.le x μ]
      exact ⟨hn.le, h₁.1.2, Or.inl h₁.1.1, h₁.2, h₂.2⟩
    let b : LBond S := ⟨(n, levelPoint S n x, μ), hLayer⟩
    have hV : layerConfig S V n μ x = V b := by simp [layerConfig, hLayer, b]
    have hV₀ : layerConfig S V₀ n μ x = V₀ b := by simp [layerConfig, hLayer, b]
    have hOne := representativeEndpointFactor_one S U₀ W u hAdm hAx hDomain hn.le h₁
    have hOne' := representativeEndpointFactor_one S U₀ W u hAdm hAx hDomain hn.le h₂
    have hVal := representativeAverage_at_level S U₀ W u hn.le μ x
    rw [hOne, hOne', _root_.inv_one, one_mul, mul_one] at hVal
    rw [hV, hV₀]
    change averaged S (W.gauge u) n μ (crd S n (levelPoint S n x)) = F μ x ∧
      averaged S U₀ n μ (crd S n (levelPoint S n x)) = averaged S U₀ n μ x
    rw [levelCoordinates S hn.le x]
    exact ⟨hVal, rfl⟩
  have hV := trans_local hSize (fun μ x hx hx' => (hAgreement μ x hx hx').1)
  have hV₀ := trans_local hSize (fun μ x hx hx' => (hAgreement μ x hx hx').2)
  change u (crd S 0 p) * ((admissibleFactorData S .mean U₀ W n).2 z *
      admissibleStepFactor S .mean U₀ n F y) = constraintFactor S .mean V V₀ (n + 1) p
  rw [← mul_assoc, hCenter, one_mul]
  simp only [admissibleStepFactor, constraintFactor, ite_eq_right hOut, blockTransport, y]
  rw [show (fun x : Pts (hS S) => trans (layerConfig S V n) z (hS S) x *
      (trans (layerConfig S V₀ n) z (hS S) x)⁻¹) =
      (fun x => trans F z (hS S) x * (trans (averaged S U₀ n) z (hS S) x)⁻¹) from
      funext fun x => by rw [hV x, hV₀ x]]

private lemma representativeEndpointFactor_eq_at_layer_end (S : SeqDom) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hSize : ∀ n < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (hAdm : Admissible S .mean U₀ u) (hAx : InAxialGauge S .mean U₀ (W.gauge u))
    (hDomain : ∀ y, AdmissibilityBlockDomain S U₀ W u y)
    {j : ℕ} (hj : j ≤ S.k) {p q : Tor (ellT S.L S.mT)} (hp : p ∈ S.TL j)
    (hpNext : p ∉ S.Ω (j + 1)) (hIn : p ∈ S.Ω j ∨ q ∈ S.Ω j)
    (hNear : dist p q ≤ sp S.L S.k j) :
    representativeEndpointFactor S U₀ W u j p =
      constraintFactor S .mean (layerData S (W.gauge u)) (layerData S U₀) j p := by
  by_cases hΩ : p ∈ S.Ω j
  · rw [representativeEndpointFactor_one S U₀ W u hAdm hAx hDomain hj ⟨⟨hΩ, hp⟩, hpNext⟩]
    cases j
    · rfl
    · simp [constraintFactor, hΩ]
  · cases j with
    | zero => exfalso; exact hΩ (by simp [S.Ω_zero])
    | succ n =>
      exact representativeEndpointFactor_eq_exterior S U₀ W u hRM hAdm hAx hDomain
        (Nat.lt_of_succ_le hj) (hSize n (Nat.lt_of_succ_le hj)) hp hΩ
        (hIn.resolve_left hΩ) hNear

/-- The scaled relative average is the normalised bond exponent, including its remainder. -/
theorem scaledRelativeAverage_eq_remMap (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (c : LBond S) :
    (c.ac : ℂ) • relativeAverage S U₀ A c = remMap S (fun _ => True) logUnit U₀ c A := by
  have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
  rw [relativeAverage, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul,
    RemainderLink.Cseq, RemainderLink.Lseq_apply]
  abel

/-- The interior and exterior endpoint identities combine to give the constraint on
an actual layer bond once the normalised configuration is read in its exponential chart. -/
theorem layerConstraintIdentityAt_of_normalized (S : SeqDom) (U₀ : Cfg[S])
    (A : Forms[S]) (u : Fine[S] → GLN) (c : LBond S)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hSize : ∀ n < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (hAdm : Admissible S .mean U₀ u)
    (hAx : InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u))
    (hDomain : ∀ y, AdmissibilityBlockDomain S U₀ (AverageHolo.moveC U₀ (aC S • A)) u y)
    (hNormalized : let W := AverageHolo.moveC U₀ (aC S • A)
      (admissibleFactorData S .mean U₀ W c.scale).1 c.val.2.2 (crd S c.scale c.val.2.1) =
        AverageHolo.moveC (averaged S U₀ c.scale)
          (Bseq (hS S) S.mT S.k (fun _ => True) logUnit U₀ (aC S • A) c.scale)
          c.val.2.2 (crd S c.scale c.val.2.1)) :
    LayerConstraintIdentityAt S U₀ A u c := by
  let W := AverageHolo.moveC U₀ (aC S • A)
  let V := layerData S (W.gauge u)
  let V₀ := layerData S U₀
  let j := c.scale
  let p := c.val.2.1
  let μ := c.val.2.2
  let q := S.bend j p μ
  have hj : j ≤ S.k := c.property.1
  have hp : p ∈ S.TL j := c.property.2.1
  have hq : q ∈ S.TL j := S.bend_mem hp μ
  have he : p + SequenceIndex.step S j μ = q := by
    dsimp only [q, SeqDom.bend]
    congr 1
    funext ν
    simp [SequenceIndex.step, Pi.single_apply]
  have hIn : p ∈ S.Ω j ∨ q ∈ S.Ω j := by
    rw [← he]
    exact c.property.2.2.1
  have hNext : p ∉ S.Ω (j + 1) := c.property.2.2.2.1
  have hNext' : q ∉ S.Ω (j + 1) := by rw [← he]; exact c.property.2.2.2.2
  have hNear : dist p q ≤ sp S.L S.k j := S.dist_bend j p μ
  have hMul := representativeEndpointFactor_eq_at_layer_end S U₀ W u hRM hSize
    hAdm hAx hDomain hj hp hNext hIn hNear
  have hMul' := representativeEndpointFactor_eq_at_layer_end S U₀ W u hRM hSize
    hAdm hAx hDomain hj hq hNext' hIn.symm (by rwa [dist_comm])
  have hLoc : levelPoint S j (crd S j p + unit _ μ) = q := by
    rw [levelPoint_step S hj, levelPoint_crd S hj hp, he]
  have hV := representativeAverage_at_level S U₀ W u hj μ (crd S j p)
  rw [hLoc, levelPoint_crd S hj hp, hMul, hMul', hNormalized] at hV
  change V c =
    constraintFactor S .mean V V₀ j p *
      (expU (Complex.I • remMap S (fun _ => True) logUnit U₀ c A) * V₀ c) *
      (constraintFactor S .mean V V₀ j q)⁻¹ at hV
  have hExp : expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U₀ A c)) =
      layerConstraintQuotient S U₀ (W.gauge u) c := by
    rw [scaledRelativeAverage_eq_remMap]
    change _ = (constraintFactor S .mean V V₀ j p)⁻¹ * V c *
      constraintFactor S .mean V V₀ j q * (V₀ c)⁻¹
    rw [hV]
    group
  exact ⟨hExp, layerConstraint_of_exponential S U₀ (W.gauge u) A c hExp⟩

/-- The relative recursion depends only on the reference fields on its chart bonds. -/
theorem Bseq_eq_BchainV_on_chart (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (n : ℕ) (hn : n ≤ S.k) (d : Fin 4) (basePoint : Fin 4 → ℤ)
    (hSize : ∀ l < n, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (V : ∀ l, Config N (nn (hS S) S.mT S.k l))
    (hRef : let base := baseOf (hS S) S.mT S.k basePoint n
      ∀ l ≤ n, ∀ μ x, RB (hS S) n d l x μ →
        averaged S U₀ l μ (img (hS S) (base l) l x) = V l μ (img (hS S) (base l) l x)) :
    let base := baseOf (hS S) S.mT S.k basePoint n
    ∀ l ≤ n, ∀ μ x, RB (hS S) n d l x μ →
      Bseq (hS S) S.mT S.k (fun _ => True) logUnit U₀ A l μ (img (hS S) (base l) l x) =
        BchainV (hS S) S.mT S.k V A l μ (img (hS S) (base l) l x) := by
  intro base l
  induction l with
  | zero => intros; rfl
  | succ l ih =>
    intro hl μ x hx
    have hlt : l < n := Nat.lt_of_succ_le hl
    have hlk : l < S.k := hlt.trans_le hn
    have hup : up (hS S) S.mT S.k l (img (hS S) (base (l + 1)) (l + 1) x) =
        img (hS S) (base l) l x :=
      up_img (hS S) S.mT S.k base l hlk
        (base_up (hS S) S.mT S.k basePoint n l hlt hlk) x hx.1
    simp only [Bseq, BchainV, hup]
    unfold relLog
    apply congrArg (fun W : GLN => (1 / Complex.I : ℂ) • LogM (W : Mat))
    apply relAvg_local (by have := hSize l hlt; omega)
    intro ν z hz hz'
    obtain ⟨w, hw, h₀, h₁, rfl⟩ := box_site (hSize l hlt) (base l) hx.1 hx.2.1 hx.2.2 ⟨hz, hz'⟩
    exact ⟨hRef l hlt.le ν w ⟨hw, h₀, h₁⟩, ih hlt.le ν w ⟨hw, h₀, h₁⟩⟩

/-- The checked local chart identifies the normalised configuration at the actual layer bond. -/
theorem layerNormalizedField_of_chart (S : SeqDom) (G : GaugeGroup N) (U₀ : Cfg[S])
    (A : Forms[S]) (c : LBond S) (basePoint : Fin 4 → ℤ) {α t : ℝ}
    (hSize : ∀ n < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n)
    (hBase : baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1)
    (hChart : AdmissibleChartLevels G S U₀ (aC S • A) c.scale c.val.2.2 basePoint α t) :
    let W := AverageHolo.moveC U₀ (aC S • A)
    (admissibleFactorData S .mean U₀ W c.scale).1 c.val.2.2 (crd S c.scale c.val.2.1) =
      AverageHolo.moveC (averaged S U₀ c.scale)
        (Bseq (hS S) S.mT S.k (fun _ => True) logUnit U₀ (aC S • A) c.scale)
        c.val.2.2 (crd S c.scale c.val.2.1) := by
  let n := c.scale
  let d := c.val.2.2
  let base := baseOf (hS S) S.mT S.k basePoint n
  let V := VBchain (hS S) S.mT S.k G U₀
  let A₀ := aC S • A
  have hTop : img (hS S) (base n) n 0 = crd S n c.val.2.1 := by
    rw [img, show qt (hS S) n 0 = 0 by funext i; simp [qt], ofs_zero]
    exact hBase
  obtain ⟨hRef, hNorm⟩ := hChart.1 n le_rfl d 0 (RB_top S n d)
  have hB := Bseq_eq_BchainV_on_chart S U₀ A₀ n c.property.1 d basePoint
    (fun l hl => hSize l (hl.trans_le c.property.1)) V
    (fun l hl μ x hx => (hChart.1 l hl μ x hx).1)
    n le_rfl d 0 (RB_top S n d)
  change averaged S U₀ n d (img (hS S) (base n) n 0) = V n d (img (hS S) (base n) n 0) at hRef
  change (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A₀) n).1 d
      (img (hS S) (base n) n 0) =
    AverageHolo.moveC (V n) (BchainV (hS S) S.mT S.k V A₀ n) d (img (hS S) (base n) n 0) at hNorm
  change Bseq (hS S) S.mT S.k (fun _ => True) logUnit U₀ A₀ n d (img (hS S) (base n) n 0) =
    BchainV (hS S) S.mT S.k V A₀ n d (img (hS S) (base n) n 0) at hB
  rw [hTop] at hRef hNorm hB
  change (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A₀) n).1 d (crd S n c.val.2.1) =
    AverageHolo.moveC (averaged S U₀ n)
      (Bseq (hS S) S.mT S.k (fun _ => True) logUnit U₀ A₀ n) d (crd S n c.val.2.1)
  rw [hNorm]
  simp only [AverageHolo.moveC, hRef, hB]

/-- The constraint identity on a represented layer bond in the checked local chart. -/
theorem retained_layerConstraintIdentityAt_of_chart (S : SeqDom) (G : GaugeGroup N) (U₀ : Cfg[S])
    (A : Forms[S]) (u : Fine[S] → GLN) (c : LBond S) (basePoint : Fin 4 → ℤ) {α t : ℝ}
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hSize : ∀ n < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n)
    (hAdm : Admissible S .mean U₀ u)
    (hAx : InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u))
    (hDomain : ∀ y, AdmissibilityBlockDomain S U₀ (AverageHolo.moveC U₀ (aC S • A)) u y)
    (hBase : baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1)
    (hChart : AdmissibleChartLevels G S U₀ (aC S • A) c.scale c.val.2.2 basePoint α t) :
    LayerConstraintIdentityAt S U₀ A u c :=
  layerConstraintIdentityAt_of_normalized S U₀ A u c hRM
    (fun j hj => le_trans (by omega) (hSize j hj)) hAdm hAx hDomain
    (layerNormalizedField_of_chart S G U₀ A c basePoint hSize hBase hChart)

/-- The reference plaquette bounds on the two endpoint blocks of
every positive layer bond. -/
def LayerConstraintRowPlaquettes (S : SeqDom) (U₀ : Cfg[S]) (α : ℝ) : Prop :=
  ∀ c : LBond S, 0 < c.scale → ∀ μ ν x, μ ≠ ν →
    PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) μ ν x →
    hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1))^2

theorem LayerConstraintRowPlaquettes.of_layers (S : SeqDom) (U₀ : Cfg[S]) (α : ℝ)
    (h : ∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) :
    LayerConstraintRowPlaquettes S U₀ α :=
  fun c _ μ ν x hμν hx =>
    h (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1) μ ν x hμν
      ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩

/-- The layer-bond chart reads only the fine plaquettes of its positive-scale rows. -/
theorem retained_layerConstraintChart_of_positive_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ →
      0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ c : LBond S,
      (0 < c.scale → ∀ μ ν x, μ ≠ ν →
        PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) →
      ∃ basePoint : Fin 4 → ℤ,
        baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1 ∧
        AdmissibleChartLevels G S U₀ (aC S • A) c.scale c.val.2.2 basePoint
          ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t) := by
  obtain ⟨δ, C₁, hδ, hC₁, hChart⟩ := admissibleFactorData_quantitative_chart G hGc h hh
  refine ⟨δ, hδ, ?_⟩
  intro S hEq hSize hRM U₀ α t hα hαδ hU ht htδ A hA c hP
  let n := c.scale
  let d := c.val.2.2
  let basePoint := c0Of S (initialFine_inLat S c)
  let base := baseOf (hS S) S.mT S.k basePoint n
  let y₀ := initialFine S c
  let L : ℝ := (2 * hS S + 1 : ℕ)
  have hn : n ≤ S.k := c.property.1
  have hBase₀ : base 0 = y₀ := baseOf_zero S (initialFine_inLat S c)
  have hBase : base n = crd S n c.val.2.1 := by
    have he := crd_ef S hn (initialFine_inLat S c)
    rw [ef_initialFine] at he
    exact he.symm
  have hReg (x : Fin 4 → ℤ) (hx : Rg (hS S) n d 0 x) :
      n ≤ S.toDomSeq.sc (img (hS S) (base 0) 0 x) + 1 := by
    rw [hBase₀, SFBounds.img_zero]
    exact Xc_scale S (by exact_mod_cast hRM) (rowIndex_mem S c) (region_Xc S (rowIndex_mem S c) x hx)
  have hΩ (x : Fin 4 → ℤ) (hx : Rg (hS S) n d 0 x) :
      img (hS S) (base 0) 0 x ∈ S.ef ⁻¹' S.Ω (n - 1) :=
    (S.toDomSeq.mem_iff _ _).2 (by have := hReg x hx; omega)
  have hInside (x : Fin 4 → ℤ) (hx : Rg (hS S) n d 0 x) :
      img (hS S) (base 0) 0 x ∈ (S.ef ⁻¹' S.Ω (n - 1)) ∩ Xc S n y₀ d := by
    refine ⟨hΩ x hx, ?_⟩
    rw [hBase₀, SFBounds.img_zero]
    exact region_Xc S (rowIndex_mem S c) x hx
  have hStep (x : Fin 4 → ℤ) (μ : Fin 4) :
      img (hS S) (base 0) 0 (x + Pi.single μ 1) =
        img (hS S) (base 0) 0 x + unit _ μ := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (x := x) (k := 0)
      (by intro i; simp) μ).symm
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.three_le_L.trans' (by decide)
  have hLpos : 0 < (S.L : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hL' : L = (S.L : ℝ) := by
    change (↑(2 * hS S + 1 : ℕ) : ℝ) = _
    rw [← L_eq S]
  have hScale : ((S.L : ℝ) ^ (n - 1))⁻¹ ≤ (S.L : ℝ) * ((S.L : ℝ) ^ n)⁻¹ := by
    have hPow : (S.L : ℝ) ^ n ≤ (S.L : ℝ) * (S.L : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL (by omega)
    rw [inv_eq_one_div, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (pow_pos hLpos _) (pow_pos hLpos _)).2 (by simpa using hPow)
  have hPlaquettes (μ ν : Fin 4) (x : Fin 4 → ℤ) (_ : BoxGeometry.Lat (Lz (hS S)) 0 x)
      (hx : Rg (hS S) n d 0 x) (hxμ : Rg (hS S) n d 0 (x + Pi.single μ 1))
      (hxν : Rg (hS S) n d 0 (x + Pi.single ν 1))
      (hxμν : Rg (hS S) n d 0 (x + Pi.single μ 1 + Pi.single ν 1)) :
      hs ((plaq U₀ μ ν (img (hS S) (base 0) 0 x) : Mat) - 1) ≤
        ((S.L : ℝ) ^ 2 * α) * ((L ^ 2)⁻¹) ^ n := by
    by_cases heq : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    have hPlaq : PlaqIn ((S.ef ⁻¹' S.Ω (n - 1)) ∩ Xc S n y₀ d) μ ν
        (img (hS S) (base 0) 0 x) := by
      refine ⟨hInside x hx, ?_, ?_, ?_⟩
      · rw [← hStep]; exact hInside _ hxμ
      · rw [← hStep]; exact hInside _ hxν
      · rw [← hStep, ← hStep]; exact hInside _ hxμν
    have hIdent : a0 S / sp S.L S.k (n - 1) = ((S.L : ℝ) ^ (n - 1))⁻¹ := by
      change eta S.L S.k / ((S.L : ℝ) ^ (n - 1) * eta S.L S.k) = _
      field_simp [(a0_pos S).ne']
    have hn₀ : 0 < n := by
      by_contra! hn₀
      have hnEq : n = 0 := by omega
      have hz := hx
      have hzμ := hxμ
      have hzν := hxν
      rw [hnEq] at hz hzμ hzν
      exact no_distinct_plaquette_in_zero_region (hS S) heq x hz hzμ hzν
    have hLocal := hP hn₀ μ ν _ heq hPlaq
    rw [hIdent] at hLocal
    refine hLocal.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hScale 2) hα).trans ?_)
    have hPowEq : (((S.L : ℝ) ^ 2)⁻¹) ^ n = (((S.L : ℝ) ^ n)⁻¹) ^ 2 := by
      calc
        _ = ((S.L : ℝ) ^ (2 * n))⁻¹ := by rw [inv_pow, pow_mul]
        _ = _ := by rw [Nat.mul_comm, pow_mul, inv_pow]
    rw [hL', hPowEq, mul_pow]
    exact le_of_eq (by ring)
  have hMove (μ : Fin 4) (x : Fin 4 → ℤ) (hx : RB (hS S) n d 0 x μ) :
      ‖(aC S • A) μ (img (hS S) (base 0) 0 x)‖ < ((S.L : ℝ) * t) * (L ^ n)⁻¹ := by
    let z := img (hS S) (base 0) 0 x
    have hReg' : n ≤ S.toDomSeq.sc z + 1 := hReg x hx.2.1
    have hz : n - 1 ≤ S.toDomSeq.sc z := by omega
    have hp : ((S.L : ℝ) ^ S.toDomSeq.sc z)⁻¹ ≤ ((S.L : ℝ) ^ (n - 1))⁻¹ :=
      inv_anti₀ (pow_pos hLpos _) (pow_le_pow_right₀ hL hz)
    have hWeight : ‖(aC S • A) μ z‖ =
        ((S.L : ℝ) ^ S.toDomSeq.sc z)⁻¹ * (vectorBlockSpacing S z * ‖A μ z‖) := by
      change ‖aC S • A μ z‖ = _
      rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
      unfold vectorBlockSpacing
      field_simp
    change ‖(aC S • A) μ z‖ < _
    rw [hWeight, hL']
    calc
      _ < ((S.L : ℝ) ^ S.toDomSeq.sc z)⁻¹ * t :=
        mul_lt_mul_of_pos_left (hA μ z) (by positivity)
      _ ≤ ((S.L : ℝ) * ((S.L : ℝ) ^ n)⁻¹) * t := mul_le_mul_of_nonneg_right (hp.trans hScale) ht
      _ = _ := by ring
  obtain ⟨hLevels, -⟩ := hChart S hEq U₀ hU n hn d basePoint
    ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t) (fun l hl => hSize l (hl.trans_le hn))
    (by positivity) hαδ (by positivity) htδ hPlaquettes (aC S • A)
    (fun ρ x hx => (hMove ρ x hx).le)
  exact ⟨basePoint, hBase, hLevels⟩

/-- Fine plaquettes on a row's two endpoint blocks suffice for its constraint chart. -/
theorem retained_layerConstraintChart_of_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ →
      0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ c : LBond S,
      (∀ μ ν x, μ ≠ ν →
        PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) →
      ∃ basePoint : Fin 4 → ℤ,
        baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1 ∧
        AdmissibleChartLevels G S U₀ (aC S • A) c.scale c.val.2.2 basePoint
          ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t) := by
  obtain ⟨δ,hδ,hChart⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  refine ⟨δ,hδ,?_⟩
  intro S hS hSize hRM U₀ α t hα hαδ hU ht htδ A hA c hP
  exact hChart S hS hSize hRM U₀ α t hα hαδ hU ht htδ A hA c (fun _ => hP)

/-- Fine regularity puts every layer bond in the chart of the constraint identity. -/
theorem retained_layerConstraintChart_of_plaquettes_active (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
      0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ c : LBond S, ∃ basePoint : Fin 4 → ℤ,
        baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1 ∧
        AdmissibleChartLevels G S U₀ (aC S • A) c.scale c.val.2.2 basePoint
          ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t) := by
  obtain ⟨δ, hδ, hRow⟩ := retained_layerConstraintChart_of_row_plaquettes G hGc h hh
  refine ⟨δ, hδ, ?_⟩
  intro S hS' hSize hRM U₀ α t hα hSmall hU hP ht htδ A hA c
  refine hRow S hS' hSize hRM U₀ α t hα hSmall hU ht htδ A hA c ?_
  intro μ ν x hμν hx
  exact hP (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1) μ ν x hμν
    ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩

/-- The local chart, with a size condition on all levels. -/
theorem retained_layerConstraintChart_of_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
      0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ c : LBond S, ∃ basePoint : Fin 4 → ℤ,
        baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1 ∧
        AdmissibleChartLevels G S U₀ (aC S • A) c.scale c.val.2.2 basePoint
          ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t) := by
  obtain ⟨δ, hδ, hChart⟩ := retained_layerConstraintChart_of_plaquettes_active G hGc h hh
  exact ⟨δ, hδ, fun S hS hSize => hChart S hS (fun l _ => hSize l)⟩

/-- The local layer-bond chart specialized to a regular reference field. -/
theorem retained_layerConstraintChart_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      RegularField S hG U₀ α → 0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ c : LBond S, ∃ basePoint : Fin 4 → ℤ,
        baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1 ∧
        AdmissibleChartLevels G S U₀ (aC S • A) c.scale c.val.2.2 basePoint
          ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t) := by
  obtain ⟨δ, hδ, hChart⟩ := retained_layerConstraintChart_of_plaquettes G hGc h hh
  refine ⟨δ, hδ, ?_⟩
  intro S hEq hSize hRM U₀ α t hα hαδ hU
  exact hChart S hEq hSize hRM U₀ α t hα hαδ hU.1 (fun j hj => (hU.2 j hj).1)

/-- The complete layer-bond identity for regular fields in the small weighted chart. -/
theorem retained_layerConstraintIdentityAt_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      RegularField S hG U₀ α → 0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ u : Fine[S] → GLN, Admissible S .mean U₀ u →
      InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u) →
      (∀ y, AdmissibilityBlockDomain S U₀ (AverageHolo.moveC U₀ (aC S • A)) u y) →
      ∀ c : LBond S, LayerConstraintIdentityAt S U₀ A u c := by
  obtain ⟨δ, hδ, hChart⟩ := retained_layerConstraintChart_regular G hGc hG h hh
  refine ⟨δ, hδ, ?_⟩
  intro S hEq hSize hRM U₀ α t hα hαδ hU ht htδ A hA u hAdm hAx hDomain c
  obtain ⟨basePoint, hBase, hLevels⟩ := hChart S hEq hSize hRM U₀ α t hα hαδ hU ht htδ A hA c
  exact retained_layerConstraintIdentityAt_of_chart S G U₀ A u c basePoint hRM (fun l _ => hSize l)
    hAdm hAx hDomain hBase hLevels

end

end CoreLean.RetainedGauge
