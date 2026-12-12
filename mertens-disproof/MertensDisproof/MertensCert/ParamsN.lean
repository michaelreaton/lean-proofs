module

public import MertensDisproof.MertensCert.Params
public import MertensDisproof.MertensDisproofSigned

@[expose] public section

/-! Generated data: the fine parameters with the second witness `y₋`, at which the exponential
sum is below `-1.09`. -/

namespace MertensDisproof.Cert

open MertensDisproof

/-- The fine parameters with `y₋` in place of `y₊`. -/
def fGn : FG := { fG with Yn := 2784581479489376339298836510111130544808658617441837709624853815579559758084678384198015185643573640798957594584446811029020815865714458717529027702571215754191949790878512910447871157153509218537 }

end MertensDisproof.Cert
