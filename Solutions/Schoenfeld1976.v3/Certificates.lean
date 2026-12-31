/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Certificates.B00
import Certificates.B01
import Certificates.B02
import Certificates.B03
import Certificates.B04
import Certificates.B05
import Certificates.B06
import Certificates.B07
import Certificates.B08
import Certificates.B09
import Certificates.B10
import Certificates.B11
import Certificates.B12
import Certificates.B13
import Certificates.B14
import Certificates.B15
import Certificates.B16
import Certificates.B17
import Certificates.B18
import Certificates.B19
import Certificates.B20
import Certificates.B21
import Certificates.B22
import Certificates.B23
import Certificates.B24
import Certificates.B25
import Certificates.B26
import Certificates.B27
import Certificates.B28
import Certificates.B29
import Certificates.B30
import Certificates.B31
import Certificates.B32
import Certificates.B33
import Certificates.B34
import Certificates.B35
import Certificates.B36
import Certificates.B37
import Certificates.B38
import Certificates.B39
import Certificates.B40
import Certificates.B41
import Certificates.B42
import Certificates.B43
import Certificates.B44
import Certificates.B45
import Certificates.B46
import Certificates.B47
import Certificates.B48
import Certificates.B49
import Certificates.B50
import Certificates.B51
import Certificates.B52
import Certificates.B53
import Certificates.B54
import Certificates.B55
import Certificates.B56
import Certificates.B57
import Certificates.B58
import Certificates.B59
import Certificates.B60
import Certificates.B61
import Certificates.B62
import Certificates.B63
import Certificates.B64
import Certificates.B65
import Certificates.B66
import Certificates.B67
import Certificates.B68
import Certificates.B69
import Certificates.B70
import Certificates.B71
import Certificates.B72
import Certificates.B73
import Certificates.B74
import Certificates.B75
import Certificates.B76
import Certificates.B77
import Certificates.B78
import Certificates.B79
import Certificates.B80
import Certificates.B81
import Certificates.B82
import Certificates.B83

/-! # Combine the certificate segments for (5.6*) -/

namespace Schoenfeld1976.v3.Certificates

theorem allPrimes : Run (0, 0) (1299989, 1298767966695) :=
  (Run.join
    (Run.join
    (Run.join
    (Run.join
    (Run.join
    (Run.join
    B00
    B01)
    (Run.join
    B02
    (Run.join
    B03
    B04)))
    (Run.join
    (Run.join
    B05
    B06)
    (Run.join
    B07
    (Run.join
    B08
    B09))))
    (Run.join
    (Run.join
    (Run.join
    B10
    B11)
    (Run.join
    B12
    (Run.join
    B13
    B14)))
    (Run.join
    (Run.join
    B15
    (Run.join
    B16
    B17))
    (Run.join
    B18
    (Run.join
    B19
    B20)))))
    (Run.join
    (Run.join
    (Run.join
    (Run.join
    B21
    B22)
    (Run.join
    B23
    (Run.join
    B24
    B25)))
    (Run.join
    (Run.join
    B26
    B27)
    (Run.join
    B28
    (Run.join
    B29
    B30))))
    (Run.join
    (Run.join
    (Run.join
    B31
    B32)
    (Run.join
    B33
    (Run.join
    B34
    B35)))
    (Run.join
    (Run.join
    B36
    (Run.join
    B37
    B38))
    (Run.join
    B39
    (Run.join
    B40
    B41))))))
    (Run.join
    (Run.join
    (Run.join
    (Run.join
    (Run.join
    B42
    B43)
    (Run.join
    B44
    (Run.join
    B45
    B46)))
    (Run.join
    (Run.join
    B47
    B48)
    (Run.join
    B49
    (Run.join
    B50
    B51))))
    (Run.join
    (Run.join
    (Run.join
    B52
    B53)
    (Run.join
    B54
    (Run.join
    B55
    B56)))
    (Run.join
    (Run.join
    B57
    (Run.join
    B58
    B59))
    (Run.join
    B60
    (Run.join
    B61
    B62)))))
    (Run.join
    (Run.join
    (Run.join
    (Run.join
    B63
    B64)
    (Run.join
    B65
    (Run.join
    B66
    B67)))
    (Run.join
    (Run.join
    B68
    B69)
    (Run.join
    B70
    (Run.join
    B71
    B72))))
    (Run.join
    (Run.join
    (Run.join
    B73
    B74)
    (Run.join
    B75
    (Run.join
    B76
    B77)))
    (Run.join
    (Run.join
    B78
    (Run.join
    B79
    B80))
    (Run.join
    B81
    (Run.join
    B82
    B83)))))))

end Schoenfeld1976.v3.Certificates
