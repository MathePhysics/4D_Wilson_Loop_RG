module

public import CoreLean.GridSupD
public import CoreLean.GridQ

@[expose] public section

/-! # The families of `lem:sup-walks` with the averages under grid maps

The terms `fac·Q'𝒟G'_ωQ'^*` and `fac·Q'G'^T_ω𝒟'Q'^*` (each average optional). The walk term `G'_ω` reads its argument
through the cut-off of its last cube (`walkTerm_read`) and its value is cut off by its first cube; the transposed walk
term reads through its first cube and is cut off by its last (`walkT_supp`). So `Q'^*` enters at the sites of one cube
(`WGrid.Qsd_near`), and `Q'` acts on a function supported near one cube (`WGrid.Qd_transport`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

section Read

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {D : Type*}

/-- **A product of factors `A_c h_c` reads its argument through the cut-off of the last factor.** -/
lemma prod_read (A h : D → Module.End ℂ V) :
    ∀ (l : List D) (hl : l ≠ []) (x y : V), h (l.getLast hl) x = h (l.getLast hl) y →
      (l.map fun c => A c * h c).prod x = (l.map fun c => A c * h c).prod y
  | [c], _, x, y, hxy => by
    rw [List.map_singleton, List.prod_singleton, mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg (A c) hxy
  | c :: d :: l, _, x, y, hxy => by
    rw [List.map_cons, List.prod_cons]
    simp only [mul_apply_eq_comp]
    rw [prod_read A h (d :: l) (List.cons_ne_nil _ _) x y hxy]

/-- **The walk term reads its argument through the cut-off of the last cube.** -/
lemma walkTerm_read (Δ : Module.End ℂ V) (h G : D → Module.End ℂ V) (q : D) (l : List D) (x y : V)
    (hxy : h ((q :: l).getLast (List.cons_ne_nil _ _)) x = h ((q :: l).getLast (List.cons_ne_nil _ _)) y) :
    WalksG.walkTerm Δ h G q l x = WalksG.walkTerm Δ h G q l y := by
  rcases l with _ | ⟨c, l⟩
  · simp only [WalksG.walkTerm, List.map_nil, List.prod_nil, mul_one, mul_apply_eq_comp]
    exact congrArg (fun z => h q (G q z)) hxy
  · simp only [WalksG.walkTerm, mul_apply_eq_comp]
    rw [prod_read (fun c => WalksG.Kp Δ (h c) * G c) h (c :: l) (List.cons_ne_nil _ _) x y hxy]

end Read

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- The sites of `□̃⁰` lie within `L^{m_w+j}` of the centre, `j` the level of the cube. -/
lemma enl0_near {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (_hq : G.CubeOK U U' q) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ enl q 0) :
    ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
  have hlev : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  have := abs_vma_enl q hx i
  rw [hlev] at this
  simpa using this

/-- The sites of `τ□̃⁰` are the images of those of `□̃⁰`. -/
lemma enl0_image {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {y : Site (SequenceAverages.N0 G.T')}
    (hy : y ∈ enl (G.cm q) 0) : ∃ z ∈ enl q 0, G.τ.map z = y := by
  have hqn := hq.2.2.1
  have hsub : enl q 0 ⊆ G.X := fun z hz => by
    have := (G.near_box hq hz 0 (fun i => by simp)).1
    rwa [ofs_zero] at this
  have hsm4 : 4 * (0 + 1) * G.T.L ^ (G.T.mM + (q.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
    have := G.hsm
    show 4 * (0 + 1) * G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
    have : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    omega
  exact G.τ.enl_image G.hk G.hL rfl q (by omega) 0 hsub hsm4 hy

/-- **The cut-off of `τ□` sees two functions only at the images of the sites of `□̃⁰`.** -/
lemma hC_agree {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    {a b : Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ x ∈ enl q 0, a (G.τ.map x) = b (G.τ.map x)) :
    hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) a = hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) b := by
  funext y
  rw [hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD']
  show ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) y : ℝ) : ℂ) • a y = ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) y : ℝ) : ℂ) • b y
  by_cases h0 : hWDir _ G.hM' G.hR' G.hD' (G.cm q) y = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  · obtain ⟨z, hz, rfl⟩ := G.enl0_image hq (hWDir_ne_enl G.hD' (G.cm q) h0)
    rw [h z hz]

/-- **The walk terms `G'_ω` under the transport on `X`.** -/
theorem walkTerm_transport [NeZero N] (U : Config N (SequenceAverages.N0 G.T))
    (U' : Config N (SequenceAverages.N0 G.T')) (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD')
      (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm) (G.τ.transportL G.X v) =
      G.τ.transportL G.X (WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD)
        (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
          (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l v) := by
  have hq := hc q List.mem_cons_self
  have e1 : WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD')
      (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm) (G.τ.transportL G.X v) =
      hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q)) (hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q)
          (((l.map G.cm).map (G.EF' U')).prod (G.τ.transportL G.X v)))) := rfl
  have e2 : WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD)
      (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
        (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l v =
      hCDir (N := N) _ G.hM G.hR G.hD q (cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q))
        (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) (hCDir (N := N) _ G.hM G.hR G.hD q
          ((l.map (G.EF U)).prod v))) := rfl
  obtain ⟨hs, hs'⟩ := G.hsuppX hq
  have hh : hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.transportL G.X ((l.map (G.EF U)).prod v)) =
      G.τ.transportL G.X (hCDir (N := N) _ G.hM G.hR G.hD q ((l.map (G.EF U)).prod v)) := by
    rw [hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD]
    exact mul_transport G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz, hs z hz⟩) hs' (G.hmapH hq) _
  rw [e1, e2, G.prodE_transport U U' l q hc v, ← hh]
  exact G.F hq _

/-- A difference of a function is nonzero only on the unit boxes of the sites where the function is nonzero. -/
lemma diffSel_supp {S : SeqDom} (U : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (𝒟 : Option (Bool × Fin 4))
    {x : Site (SequenceAverages.N0 S)} (hx : diffSel U 𝒟 g x ≠ 0) :
    ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) ∧ g (ofs x v) ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (diffSel_zero_of_box U g x h 𝒟)

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The value of `G'^T_ω` is cut off by the last cube of the walk.** -/
lemma walkT_supp [NeZero N] (U : Config N (SequenceAverages.N0 G.T)) (q : Cube G.T G.hM G.hR)
    (l : List (Cube G.T G.hM G.hR)) (x : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (z : Site (SequenceAverages.N0 G.T))
    (hz : scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD U q l x z ≠ 0) :
    z ∈ enl ((q :: l).getLast (List.cons_ne_nil _ _)) 0 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L', c, rfl⟩
  · refine hWDir_ne_enl G.hD q fun h0 => hz ?_
    unfold scalarDirichletWalkTLinear
    simp only [List.length_nil, pow_zero, one_smul, List.reverse_nil, List.map_nil, List.prod_nil, one_mul,
      mul_apply_eq_comp, hCDir_eq_mulOp G.hD]
    show ((hWDir _ G.hM G.hR G.hD q z : ℝ) : ℂ) • _ = 0
    rw [h0, Complex.ofReal_zero, zero_smul]
  · simp only [List.concat_eq_append] at hz ⊢
    have hlast : (q :: (L' ++ [c])).getLast (List.cons_ne_nil _ _) = c := by simp
    rw [hlast]
    refine hWDir_ne_enl G.hD c fun h0 => hz ?_
    unfold scalarDirichletWalkTLinear
    rw [LinearMap.smul_apply, Pi.smul_apply, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp]
    unfold scalarDirichletTransposeFactor
    simp only [mul_apply_eq_comp, hCDir_eq_mulOp G.hD]
    show _ • (((hWDir _ G.hM G.hR G.hD c z : ℝ) : ℂ) • _) = 0
    rw [h0, Complex.ofReal_zero, zero_smul, smul_zero]

/-- **The value of `G'_ω` is cut off by the first cube of the walk.** -/
lemma walkTerm_supp [NeZero N] (U : Config N (SequenceAverages.N0 G.T)) (q : Cube G.T G.hM G.hR)
    (l : List (Cube G.T G.hM G.hR)) (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (x : Site (SequenceAverages.N0 G.T))
    (hx : WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD)
      (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
        (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l v x ≠ 0) : x ∈ enl q 0 := by
  refine hWDir_ne_enl G.hD q fun h0 => hx ?_
  simp only [WalksG.walkTerm, mul_apply_eq_comp]
  rw [hCDir_eq_mulOp G.hD]
  show ((hWDir _ G.hM G.hR G.hD q x : ℝ) : ℂ) • _ = 0
  rw [h0, Complex.ofReal_zero, zero_smul]

/-- **The optional `Q'^*` at the sites within `R_d` of the centre of a cube with `CubeOK`.** -/
lemma Rq_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {c : Cube G.T G.hM G.hR} (hc : G.CubeOK U U' c) (rQ : Bool)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) {w : Site (SequenceAverages.N0 G.T)}
    (hw : ∀ i, |(w i - ciSite c i).valMinAbs| ≤ (G.Rd c.1 : ℤ)) (hwX : w ∈ G.X) :
    (if rQ then Qsd G.T' U' else 1) (G.τ.transportL G.X f) (G.τ.map w) = (if rQ then Qsd G.T U else 1) f w := by
  cases rQ
  · simp only [Bool.false_eq_true, ↓reduceIte, one_apply_eq_self]
    exact G.τ.transportL_map_mem f hwX hwX
  · simp only [↓reduceIte]
    exact G.Qsd_near hc f hw

/-- **The terms `fac·Q'G'^T_ω𝒟'Q'^*` (the averages optional) under a grid map.** -/
theorem supT_termQ [NeZero N] (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
    (𝒟' : Option (Bool × Fin 4)) (lQ rQ : Bool) (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (supFac G.T' (permSel G.τ.σ 𝒟') • ((if lQ then Qd G.T' U' else 1) *
        scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm) * diffSel U' (permSel G.τ.σ 𝒟') *
        (if rQ then Qsd G.T' U' else 1))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X ((supFac G.T 𝒟' • ((if lQ then Qd G.T U else 1) *
        scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD U q l * diffSel U 𝒟' *
        (if rQ then Qsd G.T U else 1))) f) := by
  have hq := hc q List.mem_cons_self
  have hsf : supFac G.T' (permSel G.τ.σ 𝒟') = supFac G.T 𝒟' := by
    have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
      show eta G.S'.L G.S'.k = eta G.S.L G.S.k
      rw [G.hL, G.hk]
    unfold supFac SequenceAverages.a0 permSel
    rw [he]
    cases 𝒟' <;> rfl
  have h5 := G.P5_le_Rd hq
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by
    have := hq.2.2.1; omega)
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  -- the difference of the argument at the sites of the first cube
  have hd : hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q)
      (diffSel U' (permSel G.τ.σ 𝒟') ((if rQ then Qsd G.T' U' else 1) (G.τ.transportL G.X f))) =
      hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q)
        (G.τ.transportL G.X (diffSel U 𝒟' ((if rQ then Qsd G.T U else 1) f))) := by
    refine G.hC_agree hq fun x hx => ?_
    have hb := G.near_box hq hx
    have hxX : x ∈ G.X := by
      have := (hb 0 fun i => by simp).1
      rwa [ofs_zero] at this
    rw [G.τ.transportL_map_mem _ hxX hxX]
    have hN := G.hNB _ hq.2.2.1
    have hN' := G.hNB' _ hq.2.2.1
    have hρ3 := G.hρB3 _ hq.2.2.1
    refine diffSel_agreeP (G.τ.agreeP_of_box hxX hb (by push_cast; omega) (by push_cast; omega))
      (fun w hw => ?_) 𝒟'
    have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hw i; omega
    have hs' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hw i; omega
    rw [← G.τ.map_ofs hxX (hb w hw).1 hs hs']
    exact G.Rq_near hq rQ f (fun i => (G.near_ofs q (G.enl0_near hq hx) hw (by omega) i).trans (by omega))
      (hb w hw).1
  simp only [LinearMap.smul_apply, mul_apply_eq_comp]
  rw [hsf, map_smul, walkTLinear_congr G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm) hd,
    walkTLinear_transport G.hme G.heM G.heM' G.hD G.hD' (G.τ.transportL G.X) U U' G.cm q l
      (G.F hq) (fun c hc' w => G.E (hc c (List.mem_cons_of_mem q hc')) w) _]
  congr 1
  cases lQ
  · simp only [Bool.false_eq_true, ↓reduceIte, one_apply_eq_self]
  · simp only [↓reduceIte]
    have hlast := hc _ (List.getLast_mem (List.cons_ne_nil q l))
    have h5' := G.P5_le_Rd hlast
    exact G.Qd_transport hlast _ fun x hx i =>
      ((G.enl0_near hlast (G.walkT_supp U q l _ x hx)) i).trans (by omega)

/-- **The terms `fac·Q'𝒟G'_ωQ'^*` (the averages optional) under a grid map.** -/
theorem supD_termQ [NeZero N] (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
    (𝒟 : Option (Bool × Fin 4)) (lQ rQ : Bool) (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (supFac G.T' (permSel G.τ.σ 𝒟) • ((if lQ then Qd G.T' U' else 1) * diffSel U' (permSel G.τ.σ 𝒟) *
        WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm) *
        (if rQ then Qsd G.T' U' else 1))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X ((supFac G.T 𝒟 • ((if lQ then Qd G.T U else 1) * diffSel U 𝒟 *
        WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l *
        (if rQ then Qsd G.T U else 1))) f) := by
  have hq := hc q List.mem_cons_self
  have hsf : supFac G.T' (permSel G.τ.σ 𝒟) = supFac G.T 𝒟 := by
    have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
      show eta G.S'.L G.S'.k = eta G.S.L G.S.k
      rw [G.hL, G.hk]
    unfold supFac SequenceAverages.a0 permSel
    rw [he]
    cases 𝒟 <;> rfl
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by
    have := hq.2.2.1; omega)
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hlast := hc _ (List.getLast_mem (List.cons_ne_nil q l))
  have h5 := G.P5_le_Rd hlast
  -- the optional `Q'^*` is read through the cut-off of the last cube
  have hW : WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD')
      (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm)
        ((if rQ then Qsd G.T' U' else 1) (G.τ.transportL G.X f)) =
      WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD')
      (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm)
        (G.τ.transportL G.X ((if rQ then Qsd G.T U else 1) f)) := by
    refine walkTerm_read _ _ _ _ _ _ _ ?_
    have e : (G.cm q :: l.map G.cm).getLast (List.cons_ne_nil _ _) =
        G.cm ((q :: l).getLast (List.cons_ne_nil _ _)) :=
      List.getLast_map (f := G.cm) (l := q :: l) (by simp)
    rw [e]
    refine G.hC_agree hlast fun x hx => ?_
    have hxX : x ∈ G.X := by
      have := (G.near_box hlast hx 0 fun i => by simp).1
      rwa [ofs_zero] at this
    rw [G.τ.transportL_map_mem _ hxX hxX]
    exact G.Rq_near hlast rQ f (fun i => (G.enl0_near hlast hx i).trans (by omega)) hxX
  have hsupp := G.walkTerm_supp U q l ((if rQ then Qsd G.T U else 1) f)
  simp only [LinearMap.smul_apply, mul_apply_eq_comp]
  rw [hsf, map_smul, hW, G.walkTerm_transport U U' q l hc, G.diffSel_transport hq _ hsupp 𝒟]
  congr 1
  cases lQ
  · simp only [Bool.false_eq_true, ↓reduceIte, one_apply_eq_self]
  · simp only [↓reduceIte]
    refine G.Qd_transport hq _ fun x hx => ?_
    obtain ⟨v, hv, hne⟩ := diffSel_supp U _ 𝒟 hx
    have h1 := G.enl0_near hq (hsupp _ hne)
    have hv' : ∀ i, |(-v) i| ≤ 1 := fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i
    have h2 := G.near_ofs q h1 hv' (by omega)
    rw [ofs_ofs, add_neg_cancel, ofs_zero] at h2
    exact fun i => (h2 i).trans (by omega)

end WGrid

namespace WGrid

open scoped Matrix.Norms.L2Operator

variable (G : WGrid)

/-- **`eq:walk-locality` for the families `fac·Q'G'^T_ω𝒟'Q'^*`** (`lem:sup-walks`, the averages optional): the transport on `X` carries the term of a
reversed scalar walk whose region lies in `X` to the term of the image walk, at quadruples related by `τ` on the
region; the index bijection is `eIx`. -/
theorem famTransport_supTQ {N : ℕ} [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) (𝒟' : Option (Bool × Fin 4)) (lQ rQ : Bool) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T 𝒟' •
        ((if lQ then Qd G.T Φ.U else 1) * scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U j.1.1 j.1.2 * diffSel Φ.U 𝒟' *
          (if rQ then Qsd G.T Φ.U else 1))))
      (G.ω' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T' (permSel G.τ.σ 𝒟') •
        ((if lQ then Qd G.T' Φ.U else 1) * scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ.U j.1.1 j.1.2 *
          diffSel Φ.U (permSel G.τ.σ 𝒟') * (if rQ then Qsd G.T' Φ.U else 1)))) := by
  refine ⟨G.eIx RW, fun ι => ⟨?_, fun Φ Φ' _ hEq f => ?_⟩⟩
  · -- the image walk
    show ((G.cm ι.1.1.1 :: ι.1.1.2.map G.cm).map fun c => (c, 0)).reverse =
      (((ι.1.1.1 :: ι.1.1.2).map fun c => (c, 0)).reverse).map fun c => (G.cm c.1, c.2)
    simp only [List.map_reverse, List.map_map, List.map_cons, Function.comp_def]
  · -- the terms
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    have hN3 : 3 ≤ SequenceAverages.N0 G.T := by
      have := G.hsm40
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
      omega
    have hN3' : 3 ≤ SequenceAverages.N0 G.T' := by
      have := G.hsm40'
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC')
      omega
    have hgood := G.goods ι
    -- the region of the walk and the configurations on it
    have hωX : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, enl c 9 ⊆ (G.ω RW ι.1).X :=
      (walkX_sub_iff G.wideDom _ _ ι.1.2.1 ι.1.2.2 _).1 subset_rfl
    have hU : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, ∀ z ∈ enl c 9, ∀ μ, z + CoreLean.unit _ μ ∈ enl c 9 →
        Φ'.U (G.τ.σ μ) (G.τ.map z) = Φ.U μ z := fun c hc z hz μ hzμ => by
      have hz1 := hωX c hc hz
      have hz2 := hωX c hc hzμ
      have hzX := ι.2 hz1
      have hzX' := ι.2 hz2
      have h1 := hEq.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
        (by rw [← G.τ.map_add_unit hN3 hN3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
      rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
    have hok : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, G.CubeOK Φ.U Φ'.U c := fun c hc =>
      G.cubeOK_of_region Φ.U Φ'.U c (hgood c hc).1 (hgood c hc).2 (hU c hc)
        (hEq.2.imp id fun hg z hz => hg z (hωX c hc hz))
    show (supFac G.T' (permSel G.τ.σ 𝒟') • ((if lQ then Qd G.T' Φ'.U else 1) * scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM'
        G.hD' Φ'.U (G.cm ι.1.1.1) (ι.1.1.2.map G.cm) * diffSel Φ'.U (permSel G.τ.σ 𝒟') * (if rQ then Qsd G.T' Φ'.U else 1)))
        (G.τ.transportL G.X f) =
      G.τ.transportL G.X ((supFac G.T 𝒟' • ((if lQ then Qd G.T Φ.U else 1) * scalarDirichletWalkTLinear G.hM G.hR G.hme
        G.heM G.hD Φ.U ι.1.1.1 ι.1.1.2 * diffSel Φ.U 𝒟' * (if rQ then Qsd G.T Φ.U else 1))) f)
    exact G.supT_termQ Φ.U Φ'.U 𝒟' lQ rQ ι.1.1.1 ι.1.1.2 hok f

/-- **`eq:walk-locality` for the families `fac·Q'𝒟G'_ωQ'^*`** (`lem:sup-walks`, the averages optional): the transport on `X` carries the term of a
scalar walk whose region lies in `X` to the term of the image walk, at quadruples related by `τ` on the region; the
index bijection is `eIxD`. -/
theorem famTransport_supDQ {N : ℕ} [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) (𝒟 : Option (Bool × Fin 4)) (lQ rQ : Bool) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ωD RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T 𝒟 • ((if lQ then Qd G.T Φ.U else 1) * diffSel Φ.U 𝒟 *
        WalksG.walkTerm (DeltaS G.T.toDomSeq Φ.U (SFBounds.Wf G.T Φ.U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD Φ.U r)) j.1.1 j.1.2 * (if rQ then Qsd G.T Φ.U else 1))))
      (G.ωD' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T' (permSel G.τ.σ 𝒟) • ((if lQ then Qd G.T' Φ.U else 1) * diffSel Φ.U (permSel G.τ.σ 𝒟) *
        WalksG.walkTerm (DeltaS G.T'.toDomSeq Φ.U (SFBounds.Wf G.T' Φ.U)) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' Φ.U r)) j.1.1 j.1.2 * (if rQ then Qsd G.T' Φ.U else 1)))) := by
  refine ⟨G.eIxD RW, fun ι => ⟨?_, fun Φ Φ' _ hEq f => ?_⟩⟩
  · -- the image walk
    show (G.cm ι.1.1.1 :: ι.1.1.2.map G.cm).map (fun c => (c, 0)) =
      ((ι.1.1.1 :: ι.1.1.2).map fun c => (c, 0)).map fun c => (G.cm c.1, c.2)
    simp only [List.map_map, List.map_cons, Function.comp_def]
  · -- the terms
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    have hN3 : 3 ≤ SequenceAverages.N0 G.T := by
      have := G.hsm40
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
      omega
    have hN3' : 3 ≤ SequenceAverages.N0 G.T' := by
      have := G.hsm40'
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC')
      omega
    have hX : (G.ω RW ι.1).X ⊆ G.X := by
      rw [← walkX_eq_rev]
      exact ι.2
    have hgood := G.goods ⟨ι.1, hX⟩
    -- the region of the walk and the configurations on it
    have hωX : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, enl c 9 ⊆ (G.ωD RW ι.1).X :=
      (walkX_sub_iff (RW := RW) G.wideDom _ _ ι.1.2.1 ι.1.2.2 _).1 (walkX_eq_rev _ _ _ _ _).symm.subset
    have hU : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, ∀ z ∈ enl c 9, ∀ μ, z + CoreLean.unit _ μ ∈ enl c 9 →
        Φ'.U (G.τ.σ μ) (G.τ.map z) = Φ.U μ z := fun c hc z hz μ hzμ => by
      have hz1 := hωX c hc hz
      have hz2 := hωX c hc hzμ
      have hzX := ι.2 hz1
      have hzX' := ι.2 hz2
      have h1 := hEq.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
        (by rw [← G.τ.map_add_unit hN3 hN3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
      rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
    have hok : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, G.CubeOK Φ.U Φ'.U c := fun c hc =>
      G.cubeOK_of_region Φ.U Φ'.U c (hgood c hc).1 (hgood c hc).2 (hU c hc)
        (hEq.2.imp id fun hg z hz => hg z (hωX c hc hz))
    show (supFac G.T' (permSel G.τ.σ 𝒟) • ((if lQ then Qd G.T' Φ'.U else 1) * diffSel Φ'.U (permSel G.τ.σ 𝒟) *
        WalksG.walkTerm (DeltaS G.T'.toDomSeq Φ'.U (SFBounds.Wf G.T' Φ'.U)) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' Φ'.U r)) (G.cm ι.1.1.1) (ι.1.1.2.map G.cm) * (if rQ then Qsd G.T' Φ'.U else 1)))
          (G.τ.transportL G.X f) =
      G.τ.transportL G.X ((supFac G.T 𝒟 • ((if lQ then Qd G.T Φ.U else 1) * diffSel Φ.U 𝒟 *
        WalksG.walkTerm (DeltaS G.T.toDomSeq Φ.U (SFBounds.Wf G.T Φ.U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD Φ.U r)) ι.1.1.1 ι.1.1.2 * (if rQ then Qsd G.T Φ.U else 1))) f)
    exact G.supD_termQ Φ.U Φ'.U 𝒟 lQ rQ ι.1.1.1 ι.1.1.2 hok f

end WGrid

end GridMaps
end CoreLean
