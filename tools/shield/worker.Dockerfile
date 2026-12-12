# Supply a reviewed, credential-free Linux base with /opt/lean/bin and a warm /opt/fc.
# Build from the isolated archive described in docs/shield/verification.md.
ARG RUNNER
FROM ${RUNNER}
COPY --chown=65534:65534 oma/ /opt/oma/
COPY worker.py /opt/worker.py
USER 65534:65534
WORKDIR /tmp
ENTRYPOINT ["/usr/bin/python3", "-I", "/opt/worker.py", "run"]
