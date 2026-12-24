module

public import CoreLean.RetainedTripleSetHessian
public import CoreLean.MovedPlaquette
public import CoreLean.SmallPlaquettes
public import CoreLean.RetainedTripleCurvature

@[expose] public section

/-! Curvature and transport bounds on the physical stencils of a triple on a set. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  RetainedVariational LatticeKappa BlockHolonomies LatticePaths SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

private theorem tripleSet_mul_pow_mono {j k : ℕ} (h : j ≤ k) {b : ℝ} (hb : 0 ≤ b)
    (p : ℕ) : ((S.L : ℝ)^j)^p * b ≤ ((S.L : ℝ)^k)^p*b :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) h) p) hb

/-- The moved-plaquette estimate applies to a single cube representation. -/
theorem retainedTripleSet_local_plaquette (C : Set Fine) (V U : Cfg) (X : Forms)
    {εp α₁ : ℝ} (hε : 0 ≤ εp) (hα : 0 ≤ α₁)
    (hεs : Real.sqrt N * εp ≤ 1/512) (hαs : α₁ ≤ 1/512)
    (hUX : ∀ i z, z ∈ bondsOf C i → U i z ∈ G.carrier ∧ V i z = AverageHolo.moveC U X i z)
    (hValue : ∀ i z, z ∈ bondsOf C i → (S.L : ℝ)^(S.toDomSeq.sc z) * ‖X i z‖ ≤ α₁)
    (hDiff : ∀ i j z, PlaqIn C j i z →
      ((S.L : ℝ)^(S.toDomSeq.sc z))^2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ ≤ α₁)
    {j : ℕ} {i k : Fin 4} {x : Fine} (hC : PlaqIn C i k x)
    (hΩ : PlaqIn (S.toDomSeq.Ω j) i k x)
    (hP : hs ((plaq U i k x : Matˣ) - 1 : Mat) ≤ εp * (a0 S / sp S.L S.k j)^2) :
    hs ((plaq V i k x : Matˣ) - 1 : Mat) ≤ (εp + 10*α₁) * (a0 S / sp S.L S.k j)^2 ∧
      ‖((plaq V i k x : Matˣ) - 1 : Mat)‖ ≤ (Real.sqrt N * εp + 10*α₁) * (a0 S / sp S.L S.k j)^2 := by
  let U' : Cfg := fun μ z => if z ∈ bondsOf C μ then U μ z else 1
  have hU' : IsGField G U' := by
    intro μ z
    by_cases hz : z ∈ bondsOf C μ
    · simpa only [U',ite_eq_left hz] using (hUX μ z hz).1
    · simp only [U',ite_eq_right hz,Subgroup.one_mem]
  have hLink₁ : x ∈ bondsOf C i := ⟨hC.1,hC.2.1⟩
  have hLink₂ : x + unit _ i ∈ bondsOf C k := ⟨hC.2.1,hC.2.2.2⟩
  have hLink₃ : x + unit _ k ∈ bondsOf C i :=
    ⟨hC.2.2.1,by simpa only [add_right_comm x] using hC.2.2.2⟩
  have hLink₄ : x ∈ bondsOf C k := ⟨hC.1,hC.2.2.1⟩
  have hUe (μ : Fin 4) (z : Fine) (hz : z ∈ bondsOf C μ) : U' μ z = U μ z := ite_eq_left hz
  have hUplaq := SmallPlaquettes.plaq_congr U' U i k x
    (hUe _ _ hLink₁) (hUe _ _ hLink₂) (hUe _ _ hLink₃) (hUe _ _ hLink₄)
  let a := (S.L : ℝ)^j
  have ha : 1 ≤ a := one_le_pow₀ (show (1 : ℝ) ≤ S.L by exact_mod_cast S.Lpos)
  have hSpacing : a0 S / sp S.L S.k j = 1/a := by
    change a0 S / (a * a0 S) = 1/a
    field_simp [(a0_pos S).ne', (zero_lt_one.trans_le ha).ne']
  have hP' : hs ((plaq U' i k x : Matˣ) - 1 : Mat) ≤ εp * (1/a)^2 := by
    rwa [hUplaq,← hSpacing]
  have hA (μ : Fin 4) (z : Fine) (hz : z ∈ bondsOf C μ) (hz' : z ∈ S.toDomSeq.Ω j) :
      a * ‖X μ z‖ ≤ α₁ := by
    have h := tripleSet_mul_pow_mono (S := S) ((S.toDomSeq.mem_iff z j).1 hz') (norm_nonneg (X μ z)) 1
    simpa only [a,pow_one] using h.trans (by simpa only [pow_one] using hValue μ z hz)
  have hD (μ ν : Fin 4) (hC : PlaqIn C μ ν x) (hxμ : x ∈ bondsOf C μ) :
      a^2 * ‖MovedPlaquette.Dcov U' X 1 μ ν x‖ ≤ α₁ := by
    rw [MovedPlaquette.Dcov,Complex.ofReal_one,inv_one,one_smul,hUe _ _ hxμ]
    exact (tripleSet_mul_pow_mono (S := S) ((S.toDomSeq.mem_iff x j).1 hΩ.1) (norm_nonneg _) 2).trans
      (hDiff ν μ x hC)
  have hC' : PlaqIn C k i x := ⟨hC.1,hC.2.2.1,hC.2.1,by simpa only [add_right_comm x] using hC.2.2.2⟩
  have h := MovedPlaquette.moved_plaquette G (NeZero.pos N) U' hU' X i k x one_pos ha
    hε hα hP' (hA _ _ hLink₁ hΩ.1) (hA _ _ hLink₂ hΩ.2.1)
    (hA _ _ hLink₃ hΩ.2.2.1) (hA _ _ hLink₄ hΩ.1) (hD i k hC hLink₁) (hD k i hC' hLink₄) hεs hαs
  have hMove (μ : Fin 4) (z : Fine) (hz : z ∈ bondsOf C μ) : MovedPlaquette.move U' X 1 μ z = V μ z := by
    rw [(hUX μ z hz).2]
    simp only [MovedPlaquette.move,AverageHolo.moveC,Complex.ofReal_one,one_smul,hUe _ _ hz]
  have hMovedPlaq := SmallPlaquettes.plaq_congr (MovedPlaquette.move U' X 1) V i k x
    (hMove _ _ hLink₁) (hMove _ _ hLink₂) (hMove _ _ hLink₃) (hMove _ _ hLink₄)
  rw [hMovedPlaq,hUplaq] at h
  rw [hSpacing]
  let P : Mat := plaq U i k x
  let W : Mat := plaq V i k x
  have hPb : hs (P - 1) ≤ εp*(1/a)^2 := by rwa [hSpacing] at hP
  have hSum : W - 1 = (W-P)+(P-1) := by abel
  change hs (W-1) ≤ _ ∧ ‖W-1‖ ≤ _
  constructor
  · calc
      _ = hs ((W-P)+(P-1)) := congrArg hs hSum
      _ ≤ hs (W-P) + hs (P-1) := hs_add_le _ _
      _ ≤ 10*α₁*(1/a)^2 + εp*(1/a)^2 := add_le_add (h.1.trans h.2) hPb
      _ = _ := by ring
  · calc
      _ = ‖(W-P)+(P-1)‖ := congrArg norm hSum
      _ ≤ ‖W-P‖ + ‖P-1‖ := norm_add_le _ _
      _ ≤ 10*α₁*(1/a)^2 + Real.sqrt N*(εp*(1/a)^2) := add_le_add h.2
        ((opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hPb (Real.sqrt_nonneg _)))
      _ = _ := by ring

/-- The moved bond transport bound uses the reference gauge only on the bond. -/
theorem retainedTripleSet_bond_transport {V U : Matˣ} {X : Mat}
    (hU : U ∈ G.carrier) (hX : ‖X‖ ≤ 1/32)
    (hV : V = expU (Complex.I • X) * U) (Z : Mat) :
    ‖Ad V Z‖ ≤ 2*‖Z‖ := by
  let T := Ad U Z
  have hT : ‖T‖ = ‖Z‖ := G.opNorm_Ad hU Z
  have hAd := norm_Ad_exp_sub_le hX T
  rw [hV,Ad_mul]
  change ‖Ad (expU (Complex.I • X)) T‖ ≤ _
  calc
    _ = ‖(Ad (expU (Complex.I • X)) T - T) + T‖ := by rw [sub_add_cancel]
    _ ≤ ‖Ad (expU (Complex.I • X)) T - T‖ + ‖T‖ := norm_add_le _ _
    _ ≤ 6 * ‖X‖ * ‖T‖ + ‖T‖ := add_le_add hAd le_rfl
    _ ≤ 1 * ‖Z‖ + ‖Z‖ := by
      rw [hT]
      have h6 : 6 * ‖X‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hX (by norm_num)).trans (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_right h6 (norm_nonneg Z)) le_rfl
    _ = _ := by rw [one_mul,two_mul]

/-- The actual links of each prescribed cube are complexified and both
directions of their transport have the local factor-two bound. -/
theorem retainedTripleSet_cube_bond (hCarrier : G.carrier ≤ G.complexified)
    {Z : Set (Tor (ellT S.L S.mT))} {V : Cfg} {εp α₁ : ℝ} {trivial : Prop}
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hα : α₁ ≤ 1/32) (y : Tor (ellT S.L S.mT)) (hy : y ∈ retainedTripleSetEnlargement Z)
    (i : Fin 4) (x : Fine) (hLink : x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube y) i) :
    V i x ∈ G.complexified ∧
      ∀ Y : Mat, ‖Ad (V i x) Y‖ ≤ 2*‖Y‖ ∧ ‖Ad (V i x)⁻¹ Y‖ ≤ 2*‖Y‖ := by
  obtain ⟨U,X,hUX,_,_,hValue,_⟩ := hV y hy
  obtain ⟨hU,hX,hEq⟩ := hUX i x hLink
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hSmall : ‖X i x‖ ≤ 1/32 :=
    ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hL)).trans (hValue i x hLink)).trans hα
  refine ⟨?_,fun Y => ⟨retainedTripleSet_bond_transport hU hSmall hEq Y,?_⟩⟩
  · rw [hEq]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨X i x,hX,rfl⟩) (hCarrier hU)
  · change V i x = expU (Complex.I • X i x) * U i x at hEq
    have hInv : (V i x)⁻¹ = (U i x)⁻¹ * expU (Complex.I • (-X i x)) := by
      rw [hEq,mul_inv_rev,_root_.CoreLean.expU_inv,smul_neg]
    rw [hInv,Ad_mul,G.opNorm_Ad (G.carrier.inv_mem hU)]
    exact retainedTripleSet_bond_transport (U := (1 : Matˣ)) (G.carrier.one_mem)
      (by rw [norm_neg]; exact hSmall) (by rw [mul_one]) Y

/-- In particular the transport bound holds on links starting in
the enlarged support. -/
theorem retainedTripleSet_local_bond (hCarrier : G.carrier ≤ G.complexified)
    {Z : Set (Tor (ellT S.L S.mT))} {V : Cfg} {εp α₁ : ℝ} {trivial : Prop}
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hα : α₁ ≤ 1/32) (i : Fin 4) (x : Fine) (hx : S.ef x ∈ retainedTripleSetEnlargement Z) :
    V i x ∈ G.complexified ∧
      ∀ Y : Mat, ‖Ad (V i x) Y‖ ≤ 2*‖Y‖ ∧ ‖Ad (V i x)⁻¹ Y‖ ≤ 2*‖Y‖ :=
  retainedTripleSet_cube_bond hCarrier hV hα (S.ef x) hx i x (retainedTripleSet_link_in_cube i x)

private theorem tripleSet_star_base {i u v : Fin 4} {x y : Fine}
    (hc : Contains u v y i x) : y = x ∨ ∃ k : Fin 4, y = x - unit _ k := by
  rcases hc with ⟨_, e | e⟩ | ⟨_, e | e⟩
  · exact Or.inl e
  · exact Or.inr ⟨v,eq_sub_of_add_eq e⟩
  · exact Or.inr ⟨u,eq_sub_of_add_eq e⟩
  · exact Or.inl e

/-- The fine endpoints of a plaquette through a bond are within
three fine spacings of the first endpoint of the bond. -/
theorem retainedTripleSet_star_dist {i u v : Fin 4} {x y z : Fine}
    (hc : Contains u v y i x)
    (hz : z ∈ ({y,y + unit _ u,y + unit _ v,y + unit _ u + unit _ v} : Finset Fine)) :
    dist (S.ef z) (S.ef x) ≤ 3*a0 S := by
  have hy : dist (S.ef y) (S.ef x) ≤ a0 S := by
    rcases tripleSet_star_base hc with rfl | ⟨k,rfl⟩
    · rw [dist_self]; exact (a0_pos S).le
    · have h := support_neighbor_dist S (x - unit _ k) k
      rw [sub_add_cancel,dist_comm] at h
      exact h
  have hd : dist (S.ef z) (S.ef y) ≤ 2*a0 S := by
    have ha := (a0_pos S).le
    have h₁ := support_neighbor_dist S y u
    have h₂ := support_neighbor_dist S y v
    have h₃ := support_neighbor_dist S (y + unit _ u) v
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [dist_self]; linarith only [ha]
    · linarith only [h₁,ha]
    · linarith only [h₂,ha]
    · exact (dist_triangle _ (S.ef (y + unit _ u)) _).trans
        ((add_le_add h₃ h₁).trans_eq (by ring))
  have hb := (dist_triangle (S.ef z) (S.ef y) (S.ef x)).trans (add_le_add hd hy)
  linarith only [hb]

/-- Every point of the plaquette stencil at a supported bond lies in
the local representation cube of that bond's first endpoint. -/
theorem retainedTripleSet_star_in_cube {i u v : Fin 4} {x y z : Fine}
    (hc : Contains u v y i x)
    (hz : z ∈ ({y,y + unit _ u,y + unit _ v,y + unit _ u + unit _ v} : Finset Fine)) :
    S.ef z ∈ retainedTripleSetCube (S.ef x) := by
  have hb := retainedTripleSet_star_dist hc hz
  have hscale : a0 S ≤ sp S.L S.k (S.toContSeq.D.scale (S.ef x)+1) := by
    simpa only [sp,pow_zero,one_mul,a0] using S.sp_mono (Nat.zero_le (S.toContSeq.D.scale (S.ef x)+1))
  change dist (S.ef z) (S.ef x) ≤ 8*sp S.L S.k _
  linarith only [hb,hscale,(a0_pos S).le]

private theorem tripleSet_curvature_scale {L a s w C c E n ω p : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hs : 0 < s) (hw : 0 < w)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hn : 0 ≤ n)
    (hω : ω ≤ (c/L^2)*(L*(a/s))^2)
    (hp : p ≤ C*(a^2)⁻¹*ω*(L/s*(E*n/w))) :
    w*s^3*p ≤ C*L*c*E*n := by
  have h₀ := mul_nonneg hw.le (pow_nonneg hs.le 3)
  have hm : 0 ≤ L/s*(E*n/w) := mul_nonneg (div_nonneg hL.le hs.le)
    (div_nonneg (mul_nonneg hE hn) hw.le)
  calc
    _ ≤ (w*s^3)*(C*(a^2)⁻¹*ω*(L/s*(E*n/w))) := mul_le_mul_of_nonneg_left hp h₀
    _ ≤ (w*s^3)*(C*(a^2)⁻¹*((c/L^2)*(L*(a/s))^2)*(L/s*(E*n/w))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hω (mul_nonneg hC (inv_nonneg.mpr (sq_nonneg _)))) hm) h₀
    _ = _ := by field_simp [ha.ne',hs.ne',hw.ne',hL.ne']

/-- The curvature uses the normalized Hilbert–Schmidt plaquette
bound and the Lie-valued Hessian needs no extra projection factor. -/
theorem retainedTripleSet_curvature_value (hG : G.LieInput)
    (Z : Set (Tor (ellT S.L S.mT))) (V : Cfg) (A : Forms)
    {εp α₁ c₆ θ δ₀ : ℝ} {trivial : Prop}
    (hRM : 1 ≤ S.R * S.L^S.mM) (hε : 0 ≤ εp) (hα : 0 ≤ α₁)
    (hc₆ : 0 ≤ c₆) (hc₆s : c₆ ≤ 1/512)
    (hSmall : Real.sqrt N * εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hθ : 0 ≤ θ) (hθδ : θ ≤ δ₀/8)
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) :
    landauValueNorm w (-3) (piF1 hG (S.ef ⁻¹' Z) (hessOp' (aC S) hG V A)) ≤
      (252 * (N : ℝ) * Real.sqrt N * S.L * c₆ * retainedAverageWeightLoss S δ₀) *
        landauFieldNorm V w A := by
  let Sp (x : Fine) := vectorBlockSpacing S x
  let n := landauFieldNorm V w A
  let e := c₆/(S.L : ℝ)^2
  let W := Real.exp (δ₀ * S.L)
  let CΔ := 252 * (N : ℝ) * Real.sqrt N
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL₁
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ)^2 := one_le_pow₀ hL₁
  have he : 0 ≤ e := div_nonneg hc₆ (sq_nonneg _)
  have he' : e ≤ 1/512 := (div_le_self hc₆ hL₂).trans hc₆s
  have hPsmall : Real.sqrt N * εp ≤ 1/512 :=
    (le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 10*(S.L : ℝ)^2) hα)) hSmall).trans he'
  have hαL : 10*α₁ ≤ 10*(S.L : ℝ)^2*α₁ := by
    have h := mul_le_mul_of_nonneg_right hL₂ hα
    nlinarith only [h]
  have hαe : 10*α₁ ≤ e := hαL.trans
    ((le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hε)).trans hSmall)
  have hαs : α₁ ≤ 1/512 := by linarith only [hαe,he',hα]
  have hPε : Real.sqrt N * εp + 10*α₁ ≤ e :=
    (add_le_add le_rfl hαL).trans hSmall
  have hSqrt : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    norm_num
    exact_mod_cast NeZero.pos N
  have hHSε : εp + 10*α₁ ≤ e :=
    (add_le_add (le_mul_of_one_le_left hε hSqrt) le_rfl).trans hPε
  have hW : Real.exp (θ * (4+3*(S.L : ℝ))) ≤ W := by
    apply Real.exp_le_exp.2
    have hδ : 0 ≤ δ₀ := by linarith
    have h₁ := mul_le_mul_of_nonneg_right hθδ (by positivity : 0 ≤ 4+3*(S.L : ℝ))
    have h₂ := mul_le_mul_of_nonneg_left (show 4+3*(S.L : ℝ) ≤ 8*S.L by linarith) hδ
    nlinarith only [h₁,h₂]
  have hRM' : 1 ≤ S.toDomSeq.RM := by rw [toDomSeq_RM]; exact_mod_cast hRM
  have hn : 0 ≤ n := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) A
  have hConstant : CΔ * S.L * c₆ * W ≤ CΔ * S.L * c₆ * retainedAverageWeightLoss S δ₀ := by
    apply mul_le_mul_of_nonneg_left _ (by dsimp only [CΔ]; positivity)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hL₁)
  apply landauValueNorm_le
  intro i x
  rw [neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  let d := S.ef ⁻¹' Z
  let p := hessOp' (aC S) hG V A
  let wx := landauSiteWeight w x
  have hwx : 0 < wx := hw.1 _
  change wx * (Sp x)^3 * ‖piF1 hG d p i x‖ ≤ _
  by_cases hx : x ∈ bondsOf d i
  · have hxZ : S.ef x ∈ Z := hx.1
    have hx' := retainedTripleSet_mem_enlargement hxZ (show dist (S.ef x) (S.ef x) ≤ a0 S by
      rw [dist_self]; exact (a0_pos S).le)
    obtain ⟨U,X,hUX,_,hUpla,hVal,hD⟩ := hV (S.ef x) hx'
    let C := S.ef ⁻¹' retainedTripleSetCube (S.ef x)
    let j := S.toDomSeq.sc x-1
    let t := sp S.L S.k j
    let a := a0 S
    let m := (S.L : ℝ)/Sp x*(W*n/wx)
    let ω := e*(a/t)^2
    have ha : 0 < a := a0_pos S
    have ht : 0 < t := Lattices.sp_pos S.Lpos j
    have hSpPos : 0 < Sp x := vectorBlockSpacing_pos S x
    have hj : j ≤ S.k := (Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)
    have hat : a ≤ t := by
      change a ≤ (S.L : ℝ)^j*a
      exact le_mul_of_one_le_left ha.le (one_le_pow₀ hL₁)
    have hω : ω ≤ 1/2 := by
      have hh := pow_le_pow_left₀ (div_nonneg ha.le ht.le) ((div_le_one ht).2 hat) 2
      exact (mul_le_mul_of_nonneg_left hh he).trans
        (by rw [one_pow,mul_one]; exact he'.trans (by norm_num))
    have hC (u v : Fin 4) (y : Fine) (hc : Contains u v y i x) : PlaqIn C u v y :=
      ⟨retainedTripleSet_star_in_cube hc (by simp),retainedTripleSet_star_in_cube hc (by simp),
        retainedTripleSet_star_in_cube hc (by simp),retainedTripleSet_star_in_cube hc (by simp)⟩
    have hΩ (u v : Fin 4) (y : Fine) (hc : Contains u v y i x) : PlaqIn (S.toDomSeq.Ω j) u v y := by
      have h (z : Fine) (hz : z ∈ ({y,y+unit _ u,y+unit _ v,y+unit _ u+unit _ v} : Finset Fine)) :
          z ∈ S.toDomSeq.Ω j :=
        (S.toDomSeq.mem_iff z j).2 (by have hh := (retainedHessian_stencil hRM' hx hc hz).2; omega)
      exact ⟨h y (by simp),h _ (by simp),h _ (by simp),h _ (by simp)⟩
    have hPla (u v : Fin 4) (y : Fine) (_ : u < v) (hc : Contains u v y i x) :
        ‖(plaq V u v y : Mat) - 1‖ ≤ 1/2 ∧ hs ((plaq V u v y : Mat) - 1) ≤ ω := by
      have hC' := hC u v y hc
      have hΩ' := hΩ u v y hc
      have hP' := hUpla j hj u v y
        ⟨⟨hC'.1,hΩ'.1⟩,⟨hC'.2.1,hΩ'.2.1⟩,⟨hC'.2.2.1,hΩ'.2.2.1⟩,⟨hC'.2.2.2,hΩ'.2.2.2⟩⟩
      have h := retainedTripleSet_local_plaquette C V U X hε hα hPsmall hαs
        (fun b z hz => ⟨(hUX b z hz).1,(hUX b z hz).2.2⟩) hVal
        (fun b k z hz => (le_add_of_nonneg_left (mul_nonneg (by positivity) (norm_nonneg _))).trans
          (hD b k z hz)) hC' hΩ' hP'
      have hq : 0 ≤ (a/t)^2 := sq_nonneg _
      exact ⟨(h.2.trans (mul_le_mul_of_nonneg_right hPε hq)).trans hω,
        h.1.trans (mul_le_mul_of_nonneg_right hHSε hq)⟩
    have hTr (b : Fin 4) (z : Fine) (hz : z ∈ bondsOf C b) (Y : Mat) :
        ‖Ad (V b z) Y‖ ≤ 2*‖Y‖ := by
      have hv := (le_mul_of_one_le_left (norm_nonneg (X b z)) (one_le_pow₀ hL₁)).trans (hVal b z hz)
      exact retainedTripleSet_bond_transport (hUX b z hz).1 (hv.trans (hαs.trans (by norm_num)))
        (hUX b z hz).2.2 Y
    have hSample (u v : Fin 4) (y : Fine) (hc : Contains u v y i x) (z : Fine)
        (hz : z ∈ ({y,y+unit _ u,y+unit _ v,y+unit _ u+unit _ v} : Finset Fine)) (b : Fin 4) :
        ‖A b z‖ ≤ m := by
      have hwt := triple_star_weight hRM w hθ hw x y z u v (tripleSet_star_base hc) hz
      have hwt' := hwt.trans (mul_le_mul_of_nonneg_right hW (hw.1 _).le)
      have hSc := (retainedHessian_stencil hRM' hx hc hz).2
      have hRaw := (landauValue_sample_le w (-1) A b z).trans (show _ ≤ n from le_max_left _ _)
      have hRaw' : landauSiteWeight w z * (Sp z)^1 * ‖A b z‖ ≤ n := by
        simpa only [neg_neg,Real.rpow_one,pow_one] using hRaw
      simpa only [m,pow_one] using
        triple_scaled_sample w hw.1 (Real.exp_pos _).le (norm_nonneg _) 1 hwt' hSc hRaw'
    have hBound : ‖p i x‖ ≤ CΔ * (‖aC S‖^2)⁻¹ * ω * m := by
      have h := norm_hessOp'_le (aC S) hG (aC_ne S) (SFBounds.one_lt_NF S) V A i x hPla
        (fun u v y _ hc Y => ⟨hTr u y ⟨(hC u v y hc).1,(hC u v y hc).2.1⟩ Y,
          hTr v y ⟨(hC u v y hc).1,(hC u v y hc).2.2.1⟩ Y⟩)
        (fun u v y _ hc => ⟨hSample u v y hc _ (by simp) _,hSample u v y hc _ (by simp) _,
          hSample u v y hc _ (by simp) _,hSample u v y hc _ (by simp) _⟩)
      simpa only [CΔ,mul_assoc] using h
    have hSp : Sp x ≤ (S.L : ℝ)*t := by
      have h := S.sp_mono (show S.toDomSeq.sc x ≤ j+1 by dsimp only [j]; omega)
      rw [SeqDom.sp_succ] at h
      simpa only [Sp,t,vectorBlockSpacing,sp,mul_comm] using h
    have hRat : a/t ≤ (S.L : ℝ)*(a/Sp x) := by
      apply (div_le_iff₀ ht).2
      rw [mul_comm (S.L : ℝ),mul_assoc,div_mul_eq_mul_div]
      exact (le_div_iff₀ hSpPos).2 (mul_le_mul_of_nonneg_left hSp ha.le)
    have hω' : ω ≤ e*((S.L : ℝ)*(a/Sp x))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ha.le ht.le) hRat 2) he
    have hp : piF1 hG d p i x = p i x := by
      change (bondsOf d i).indicator (fun z => piProj hG (p i z)) x = p i x
      rw [Set.indicator_of_mem hx]
      exact proj_eq hG (hessOp'_mem (aC S) hG V A i x) (by simp [ntr])
    have hnA : ‖aC S‖ = a := Complex.norm_of_nonneg ha.le
    rw [hnA] at hBound
    rw [hp]
    have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
    have hScaled : wx * (Sp x)^3 * ‖p i x‖ ≤ CΔ * S.L * c₆ * W * n :=
      tripleSet_curvature_scale hL₀ ha hSpPos hwx hCΔ (Real.exp_pos _).le hn hω' hBound
    exact hScaled.trans (mul_le_mul_of_nonneg_right hConstant hn)
  · have hp : piF1 hG d p i x = 0 := by
      change (bondsOf d i).indicator (fun z => piProj hG (p i z)) x = 0
      exact Set.indicator_of_notMem hx _
    rw [hp,norm_zero,mul_zero]
    exact mul_nonneg (by unfold retainedAverageWeightLoss; positivity) hn

end

end CoreLean.WalkLocal
