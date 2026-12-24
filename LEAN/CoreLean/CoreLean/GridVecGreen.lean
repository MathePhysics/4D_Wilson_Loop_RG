module

public import CoreLean.GridRDtrans
public import CoreLean.GridLocalLayer

@[expose] public section

/-! # The vector Green function of the local sequence of a cube under grid maps

`GridMap.transportF1L`: the transport of `1`-forms on a set as a linear map. `GridMap.cinv_map_F1`: the compressed
inverse on the `𝔤^c`-valued `1`-forms on the bonds of a set `Ω ⊆ X` (`piF1`) is carried by the transport on `Ω`
when the operators agree at the bonds of `Ω` on the forms supported there, in both invertibility cases. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ} {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The transport of `1`-forms on a set `Y` as a linear map.** -/
def GridMap.transportF1L (τ : GridMap T T' n X) (Y : Set (Site (SequenceAverages.N0 T))) :
    Form1 N (SequenceAverages.N0 T) →ₗ[ℂ] Form1 N (SequenceAverages.N0 T') where
  toFun A := τ.transportF1 Y A
  map_add' A B := by
    funext μ
    exact map_add (τ.transportL Y) (A _) (B _)
  map_smul' c A := by
    funext μ
    exact map_smul (τ.transportL Y) c (A _)

lemma GridMap.transportF1L_apply (τ : GridMap T T' n X) (Y : Set (Site (SequenceAverages.N0 T)))
    (A : Form1 N (SequenceAverages.N0 T)) (μ : Fin 4) : τ.transportF1L Y A (τ.σ μ) = τ.transportL Y (A μ) :=
  GridMap.transportF1_apply τ Y A μ

/-- The transport on `Ω ⊆ X` of a function supported in `Ω` is its transport on `X`. -/
lemma GridMap.transportL_eq_X (τ : GridMap T T' n X) {Ω : Set (Site (SequenceAverages.N0 T))}
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (hf : ∀ z, z ∉ Ω → f z = 0) :
    τ.transportL Ω f = τ.transportL X f := by
  funext y
  by_cases hy : ∃ z, z ∈ X ∩ X ∧ τ.map z = y
  · obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hy
    rw [τ.transportL_map_mem f hz hz]
    by_cases hzΩ : z ∈ Ω
    · exact τ.transportL_map_mem f hz hzΩ
    · rw [τ.transportL_map_nmem f hz hzΩ, hf z hzΩ]
  · rw [τ.transportL_nmem f hy, τ.transportL_nmem f fun ⟨z, ⟨_, hzX⟩, hzy⟩ => hy ⟨z, ⟨hzX, hzX⟩, hzy⟩]

open Classical in
/-- `π_{Ω}` on `1`-forms at a bond. -/
lemma piF1_apply {m : ℕ} [NeZero m] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (Ω : Set (Site m))
    (A : Form1 N m) (μ : Fin 4) (x : Site m) :
    SequenceOperators.piF1 hG Ω A μ x =
      if x ∈ Ω ∧ x + unit m μ ∈ Ω then piProj hG (A μ x) else 0 := by
  classical
  show (SequenceOperators.bondsOf Ω μ).indicator (fun x => piProj hG (A μ x)) x = _
  rw [Set.indicator_apply]
  by_cases h : x ∈ Ω ∧ x + unit m μ ∈ Ω
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show x ∈ SequenceOperators.bondsOf Ω μ from h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show x ∉ SequenceOperators.bondsOf Ω μ from h)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **A grid map carries the compressed inverses on the `𝔤^c`-valued `1`-forms of a set**, in both invertibility
cases. -/
theorem GridMap.cinv_map_F1 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (τ : GridMap T T' n X)
    {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
    (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y)
    (hstep : ∀ x ∈ Ω, ∀ μ, x + unit (SequenceAverages.N0 T) μ ∈ X ∧
      τ.map (x + unit (SequenceAverages.N0 T) μ) = τ.map x + unit (SequenceAverages.N0 T') (τ.σ μ))
    {Top : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {Top' : Module.End ℂ (Form1 N (SequenceAverages.N0 T'))}
    (hpt : ∀ x ∈ Ω, ∀ v μ, x + unit (SequenceAverages.N0 T) μ ∈ Ω →
      Top' (τ.transportF1L Ω (SequenceOperators.piF1 hG Ω v)) (τ.σ μ) (τ.map x) =
        Top (SequenceOperators.piF1 hG Ω v) μ x)
    (g : Form1 N (SequenceAverages.N0 T)) :
    τ.transportF1L Ω (cinv (SequenceOperators.piF1 hG Ω) Top g) =
      cinv (SequenceOperators.piF1 hG Ω') Top' (τ.transportF1L Ω g) := by
  classical
  have hoff : ∀ (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (y : Site (SequenceAverages.N0 T')),
      y ∉ Ω' → τ.transportL Ω f y = 0 := fun f y hy =>
    τ.transportL_nmem f fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy (hxy ▸ hΩmap x hxΩ)
  -- the bonds of `Ω` and of `Ω'` correspond
  have hbond : ∀ x ∈ Ω, ∀ μ, (τ.map x ∈ Ω' ∧ τ.map x + unit (SequenceAverages.N0 T') (τ.σ μ) ∈ Ω' ↔
      x ∈ Ω ∧ x + unit (SequenceAverages.N0 T) μ ∈ Ω) := fun x hx μ => by
    obtain ⟨hxe, hτe⟩ := hstep x hx μ
    constructor
    · rintro ⟨-, h2⟩
      rw [← hτe] at h2
      obtain ⟨z, hz, hze⟩ := hΩ' _ h2
      exact ⟨hx, (τ.injOn (hΩX hz) hxe hze) ▸ hz⟩
    · rintro ⟨-, h2⟩
      exact ⟨hΩmap x hx, hτe ▸ hΩmap _ h2⟩
  have hoffb : ∀ y : Site (SequenceAverages.N0 T'), y ∉ Ω' → ∀ μ,
      ¬ (y ∈ Ω' ∧ y + unit (SequenceAverages.N0 T') μ ∈ Ω') := fun y hy μ h => hy h.1
  have hP : ∀ v, SequenceOperators.piF1 hG Ω (SequenceOperators.piF1 hG Ω v) = SequenceOperators.piF1 hG Ω v :=
    SequenceOperators.piF1_idem hG Ω
  have hP' : ∀ v, SequenceOperators.piF1 hG Ω' (SequenceOperators.piF1 hG Ω' v) =
      SequenceOperators.piF1 hG Ω' v := SequenceOperators.piF1_idem hG Ω'
  refine cinv_transport_gen (τ.transportF1L Ω) hP hP' (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
    (fun u hu h0 => ?_) g
  · funext μ' y
    obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    rw [τ.transportF1L_apply, piF1_apply]
    by_cases hy : y ∈ Ω'
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [τ.transportL_map_mem _ (hΩX hx) hx, τ.transportF1L_apply, τ.transportL_map_mem _ (hΩX hx) hx, piF1_apply]
      by_cases hb : x ∈ Ω ∧ x + unit (SequenceAverages.N0 T) μ ∈ Ω
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true ((hbond x hx μ).2 hb))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hb ((hbond x hx μ).1 h))]
    · rw [hoff _ y hy, ite_eq_right_of_eq_false _ _ (eq_false (hoffb y hy _))]
  · funext μ' y
    obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    rw [piF1_apply, τ.transportF1L_apply]
    by_cases hy : y ∈ Ω'
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [τ.transportL_map_mem _ (hΩX hx) hx, piF1_apply]
      by_cases hb : x ∈ Ω ∧ x + unit (SequenceAverages.N0 T) μ ∈ Ω
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true ((hbond x hx μ).2 hb)),
          hpt x hx v μ hb.2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hb ((hbond x hx μ).1 h))]
    · rw [hoff _ y hy, ite_eq_right_of_eq_false _ _ (eq_false (hoffb y hy _))]
  · refine ⟨SequenceOperators.piF1 hG Ω (fun μ x => w (τ.σ μ) (τ.map x)), hP _, ?_⟩
    funext μ' y
    obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    rw [τ.transportF1L_apply]
    by_cases hy : y ∈ Ω'
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [τ.transportL_map_mem _ (hΩX hx) hx, piF1_apply]
      conv_rhs => rw [← hw]
      rw [piF1_apply]
      by_cases hb : x ∈ Ω ∧ x + unit (SequenceAverages.N0 T) μ ∈ Ω
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true ((hbond x hx μ).2 hb))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hb ((hbond x hx μ).1 h))]
    · rw [hoff _ y hy, ← hw, piF1_apply, ite_eq_right_of_eq_false _ _ (eq_false (hoffb y hy _))]
  · funext μ x
    by_cases hx : x ∈ Ω
    · have h1 : τ.transportF1L Ω u (τ.σ μ) (τ.map x) = u μ x := by
        rw [τ.transportF1L_apply]; exact τ.transportL_map_mem _ (hΩX hx) hx
      rw [← h1, h0]
      rfl
    · rw [← hu, piF1_apply, ite_eq_right_of_eq_false _ _
        (eq_false fun (h : x ∈ Ω ∧ x + unit (SequenceAverages.N0 T) μ ∈ Ω) => hx h.1)]
      rfl

/-- **`R = π_Ω - P` depends on its argument through `π_Ω`**, for `G' = cinv(π_Ω)(T)`. -/
lemma Rop_P0 {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {P0 Top : Module.End ℂ V}
    (hP0 : ∀ v, P0 (P0 v) = P0 v) (PB : Module.End ℂ W) (Q : V →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V) (h : V) :
    Rop P0 PB (cinv P0 Top) Q Qs h = Rop P0 PB (cinv P0 Top) Q Qs (P0 h) := by
  show P0 h - Xop PB (cinv P0 Top) Q Qs h = P0 (P0 h) - Xop PB (cinv P0 Top) Q Qs (P0 h)
  rw [hP0, Xop_apply, Xop_apply, cinv_P hP0]

/-- **`R_D` takes its values in `Ω`.** -/
lemma RsD_supp [NeZero N] (S : SeqDom) {GG : GaugeGroup N} (hG : GG.LieInput)
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℝ) (Ω : Set (Site (SequenceAverages.N0 S)))
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 S)} (hz : z ∉ Ω) :
    SFBounds.RsD S hG inN log U aa Ω g z = 0 := by
  show SequenceOperators.piF0 hG Ω g z - SequenceOperators.Gp S hG inN log U aa Ω _ z = 0
  rw [Gp_supp S hG inN log U aa Ω _ hz, sub_zero]
  show Ω.indicator (fun x => piProj hG (g x)) z = 0
  exact Set.indicator_of_notMem hz _

/-- **`R_D` depends on its argument through `π_Ω`.** -/
lemma RsD_P0 [NeZero N] (S : SeqDom) {GG : GaugeGroup N} (hG : GG.LieInput)
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℝ) (Ω : Set (Site (SequenceAverages.N0 S)))
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    SFBounds.RsD S hG inN log U aa Ω g = SFBounds.RsD S hG inN log U aa Ω (SequenceOperators.piF0 hG Ω g) :=
  Rop_P0 (SequenceOperators.piF0_idem hG Ω) _ _ _ g

namespace WGrid

variable (G : WGrid)

/-- **The operator of the vector Green function of a cube with `CubeOK`** is `Δ_{𝖺,D}` of its local sequence on its
ball. -/
lemma vectorCubeOp_eq [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    vectorCubeOp G.hM G.hR G.hme G.heM G.hD hG U q =
        SFBounds.DeltaAD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
          (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL q (G.hjT hq)).toSeqDom).ne') ∧
      vectorCubeOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) =
        SFBounds.DeltaAD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
          (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0))
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL' q (G.hjT' hq)).toSeqDom).ne') := by
  obtain ⟨h1, -, h3, -⟩ := G.dir_op_eq hq
  constructor
  · unfold vectorCubeOp
    refine (dite_eq_left_of_eq_true (eq_true hq.1)).trans ?_
    exact congrArg (fun Ω => SFBounds.DeltaAD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL q (G.hjT hq)).toSeqDom).ne')) h1
  · unfold vectorCubeOp
    refine (dite_eq_left_of_eq_true (eq_true hq.2.1)).trans ?_
    exact congrArg (fun Ω => SFBounds.DeltaAD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL' q (G.hjT' hq)).toSeqDom).ne')) h3

end WGrid

namespace WGrid

variable (G : WGrid)

/-- `12 ≤ P`. -/
lemma P_ge_12 (j : ℕ) : (12 : ℤ) ≤ ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by
  have hL12 : 12 ≤ G.S.L ^ (G.mw + j) :=
    (show 12 ≤ G.S.L ^ G.mw from G.hM).trans (Nat.pow_le_pow_right G.S.Lpos (by omega))
  exact_mod_cast hL12

/-- **`Δ_{𝖺,D}` of the local sequences agree at the bonds of the ball** on the transports of the forms on its bonds. -/
theorem deltaAD_pt [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
    (v : Form1 N (SequenceAverages.N0 G.T)) (μ : Fin 4)
    (hxe : x + unit (SequenceAverages.N0 G.T) μ ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q
      ((G.DL q (G.hjT hq)).ρ 0)) :
    SFBounds.DeltaAD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
        (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0))
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL' q (G.hjT' hq)).toSeqDom).ne')
        (G.τ.transportF1L (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
          (SequenceOperators.piF1 hG (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) v))
        (G.τ.σ μ) (G.τ.map x) =
      SFBounds.DeltaAD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL q (G.hjT hq)).toSeqDom).ne')
        (SequenceOperators.piF1 hG (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) v)
        μ x := by
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  set Ω := ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  set Ω' := ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) with hΩ'def
  set A := SequenceOperators.piF1 hG Ω v with hAdef
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hP12 := G.P_ge_12 q.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hRd0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  -- the support of `A`
  have hAΩ : ∀ ρ z, A ρ z ≠ 0 → z ∈ Ω := fun ρ z hz => by
    by_contra hzΩ
    apply hz
    rw [hAdef, piF1_apply, ite_eq_right_of_eq_false _ _
      (eq_false fun (h : z ∈ Ω ∧ z + unit (SequenceAverages.N0 G.T) ρ ∈ Ω) => hzΩ h.1)]
  have hAn : ∀ ρ z, A ρ z ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) z := fun ρ z hz =>
    (G.ball_facts hq (hAΩ ρ z hz)).2.2.2.1
  have hJ : G.τ.transportF1L Ω A = G.τ.transportF1 G.X A := by
    funext ρ
    exact G.τ.transportL_eq_X (A _) fun z hz => by
      by_contra h0
      exact hz (hAΩ _ z h0)
  have hxX := hΩX hx
  have hxeX := hΩX hxe
  obtain ⟨-, -, -, hxc, hboxx⟩ := G.ball_facts hq hx
  have hU : U' (G.τ.σ μ) (G.τ.map x) = U μ x := by
    have := (hboxx 0 (fun i => by simp)).2.1 μ
    rwa [ofs_zero] at this
  have hτe : G.τ.map (x + unit (SequenceAverages.N0 G.T) μ) = G.τ.map x + unit (SequenceAverages.N0 G.T') (G.τ.σ μ) := by
    have hw : ∀ i, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (c := 1) (by simp)
    rw [add_unit_eq_ofs, add_unit_eq_ofs]
    have hbx := G.box_gen hq hxc (r := 1) (by omega)
    exact (G.τ.map_ofs hxX (hbx _ hw).1 (fun i => by have := hw i; omega) (fun i => by have := hw i; omega)).trans
      (congrArg (ofs (G.τ.map x)) (single_comp_symm G.τ.σ μ 1))
  have ha0 : ((SequenceAverages.a0 (G.DL' q (G.hjT' hq)).toSeqDom : ℝ) : ℂ) =
      ((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) := G.a0_eq
  set a : ℂ := ((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) with hadef
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL q (G.hjT hq)).toSeqDom).ne'
  -- the Hessian
  have e1 : hessOp a hG U' (G.τ.transportF1 G.X A) (G.τ.σ μ) (G.τ.map x) = hessOp a hG U A μ x := by
    have h := G.hessOp_transport hG a ha hq (G.Rd q.1 : ℤ) hRd0 (by omega) (by omega) (by omega) A
      (fun ρ y hy => hAn ρ y hy)
    exact (congrFun (congrFun h (G.τ.σ μ)) (G.τ.map x)).trans
      ((congrFun (GridMap.transportF1_apply G.τ G.X _ μ) (G.τ.map x)).trans (G.τ.transportL_map_mem _ hxX hxX))
  -- the constraint operator
  have e3 : SequenceAverages.constraintOp (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' ((1 : ℝ) : ℂ) (G.τ.transportF1 G.X A) (G.τ.σ μ) (G.τ.map x) =
      SequenceAverages.constraintOp (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U ((1 : ℝ) : ℂ) A μ x := by
    have h := G.constraintOpL_transport hq hρd ((1 : ℝ) : ℂ) A hAn
    exact (congrFun (congrFun h (G.τ.σ μ)) (G.τ.map x)).trans
      ((congrFun (GridMap.transportF1_apply G.τ G.X _ μ) (G.τ.map x)).trans (G.τ.transportL_map_mem _ hxX hxX))
  -- `D^*` at the sites of the ball
  have hDs : ∀ z ∈ Ω, Ds1 a U' (G.τ.transportF1 G.X A) (G.τ.map z) = Ds1 a U A z := fun z hz => by
    obtain ⟨hzX, -, -, hzc, -⟩ := G.ball_facts hq hz
    have hbz := G.box_gen hq hzc (r := ((2 : ℕ) : ℤ)) (by omega)
    refine Ds1_agreeP a (G.τ.agreeP_of_box hzX hbz (by omega) (by omega)) fun w hw ρ => ?_
    have hw2 : ∀ i, |w i| ≤ ((2 : ℕ) : ℤ) := fun i => (hw i).trans (by norm_num)
    rw [← G.τ.map_ofs hzX (hbz w hw2).1 (fun i => by have := hw2 i; omega) (fun i => by have := hw2 i; omega),
      GridMap.transportF1_apply]
    exact G.τ.transportL_map_mem (A ρ) (hbz w hw2).1 (hbz w hw2).1
  have hP0 : SequenceOperators.piF0 hG Ω' (Ds1 a U' (G.τ.transportF1 G.X A)) =
      G.τ.transportL Ω (SequenceOperators.piF0 hG Ω (Ds1 a U A)) := by
    funext y
    show Ω'.indicator (fun x => piProj hG (Ds1 a U' (G.τ.transportF1 G.X A) x)) y =
      G.τ.transportL Ω (Ω.indicator (fun x => piProj hG (Ds1 a U A x))) y
    by_cases hy : y ∈ Ω'
    · obtain ⟨z, hz, rfl⟩ := hΩ' y hy
      rw [Set.indicator_of_mem hy, G.τ.transportL_map_mem _ (hΩX hz) hz, Set.indicator_of_mem hz, hDs z hz]
    · rw [Set.indicator_of_notMem hy, G.τ.transportL_nmem _ fun ⟨z, ⟨hzΩ, _⟩, hzy⟩ => hy (hzy ▸ hΩmap z hzΩ)]
  have hR : SFBounds.RsD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω' (Ds1 a U' (G.τ.transportF1 G.X A)) =
      G.τ.transportL Ω (SFBounds.RsD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (Ds1 a U A)) :=
    (RsD_P0 (G.DL' q (G.hjT' hq)).toSeqDom hG _ _ U' 1 Ω' _).trans
      ((congrArg (SFBounds.RsD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω') hP0).trans
      ((G.RsD_transport hG hq _).symm.trans (congrArg (G.τ.transportL Ω)
        (RsD_P0 (G.DL q (G.hjT hq)).toSeqDom hG _ _ U 1 Ω _).symm)))
  -- `D R_D D^*`
  have e2 : D0 a U' (SFBounds.RsD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω' (Ds1 a U' (G.τ.transportF1 G.X A))) (G.τ.σ μ) (G.τ.map x) =
      D0 a U (SFBounds.RsD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (Ds1 a U A)) μ x := by
    rw [hR]
    set h := SFBounds.RsD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (Ds1 a U A) with hhdef
    show a⁻¹ • (Ad (U' (G.τ.σ μ) (G.τ.map x)) (G.τ.transportL Ω h (G.τ.map x + unit (SequenceAverages.N0 G.T') (G.τ.σ μ))) -
        G.τ.transportL Ω h (G.τ.map x)) = a⁻¹ • (Ad (U μ x) (h (x + unit (SequenceAverages.N0 G.T) μ)) - h x)
    rw [hU, ← hτe, G.τ.transportL_map_mem h hxeX hxe, G.τ.transportL_map_mem h hxX hx]
  have hsplit : ∀ (S : SeqDom) (U₀ : Config N (SequenceAverages.N0 S)) (Ω₀ : Set (Site (SequenceAverages.N0 S)))
      (ha₀ : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) (B : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (y : Site (SequenceAverages.N0 S)),
      SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1 Ω₀ ha₀ B μ y =
        hessOp ((SequenceAverages.a0 S : ℝ) : ℂ) hG U₀ B μ y +
          D0 ((SequenceAverages.a0 S : ℝ) : ℂ) U₀ (SFBounds.RsD S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1 Ω₀ (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U₀ B)) μ y +
          SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀
            ((1 : ℝ) : ℂ) B μ y := fun _ _ _ _ _ _ _ => rfl
  refine (hsplit (G.DL' q (G.hjT' hq)).toSeqDom U' Ω'
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL' q (G.hjT' hq)).toSeqDom).ne')
    (G.τ.transportF1L Ω A) (G.τ.σ μ) (G.τ.map x)).trans (Eq.trans ?_ (hsplit (G.DL q (G.hjT hq)).toSeqDom U Ω
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL q (G.hjT hq)).toSeqDom).ne') A μ x).symm)
  rw [ha0, hJ]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) e3

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The unit steps from the sites of the ball stay in `X` and are carried by `τ`. -/
lemma ball_step {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) (μ : Fin 4) :
    x + unit (SequenceAverages.N0 G.T) μ ∈ G.X ∧
      G.τ.map (x + unit (SequenceAverages.N0 G.T) μ) = G.τ.map x + unit (SequenceAverages.N0 G.T') (G.τ.σ μ) := by
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hP12 := G.P_ge_12 q.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  obtain ⟨hxX, -, -, hxc, -⟩ := G.ball_facts hq hx
  have hw : ∀ i, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (c := 1) (by simp)
  have hbx := G.box_gen hq hxc (r := 1) (by omega)
  rw [add_unit_eq_ofs, add_unit_eq_ofs]
  exact ⟨(hbx _ hw).1,
    (G.τ.map_ofs hxX (hbx _ hw).1 (fun i => by have := hw i; omega) (fun i => by have := hw i; omega)).trans
      (congrArg (ofs (G.τ.map x)) (single_comp_symm G.τ.σ μ 1))⟩

/-- **The vector Green function `G_□` of a cube with `CubeOK` under the transport on its ball**:
`J_Ω G_□ = G_{τ□} J_Ω`, in both invertibility cases. -/
theorem vectorCubeGreen_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR}
    (hq : G.CubeOK U U' q) (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (g : Form1 N (SequenceAverages.N0 G.T)) :
    G.τ.transportF1L (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
        (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g) =
      vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (G.τ.transportF1L (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g) := by
  obtain ⟨h1, -, h3, -⟩ := G.dir_op_eq hq
  obtain ⟨o1, o2⟩ := G.vectorCubeOp_eq hG hq
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  unfold vectorCubeGreen
  rw [h1, h3, o1, o2]
  exact G.τ.cinv_map_F1 hG hΩX hΩmap hΩ' (fun x hx μ => G.ball_step hq hρd hx μ)
    (fun x hx v μ hxe => G.deltaAD_pt hG hq hρd hx v μ hxe) g

end WGrid

end GridMaps
end CoreLean
